"""Finite numerical diagnostics. The analytic lower bound uses a different smooth cutoff."""
from datetime import datetime, timezone
from math import factorial

import numpy as np
import scipy
from scipy.integrate import solve_ivp
from scipy.special import expit


def cutoff(d, N):
    x = 3-np.abs(d)/N
    c = np.zeros((5,len(d)))
    c[0,x>=1] = 1.
    mask = (x>0) & (x<1)
    u = x[mask]
    h = -np.sign(d[mask])/N
    g = [factorial(j)*h**j*((1-u)**(-j-1)-(-1)**j*u**(-j-1)) for j in range(5)]
    a = expit(g[0])
    b1 = a*expit(-g[0])
    b2 = b1*(1-2*a)
    b3 = b1*(1-6*a+6*a*a)
    b4 = b1*(1-14*a+36*a*a-24*a**3)
    c[0,mask] = a
    c[1,mask] = b1*g[1]
    c[2,mask] = b2*g[1]**2+b1*g[2]
    c[3,mask] = b3*g[1]**3+3*b2*g[1]*g[2]+b1*g[3]
    c[4,mask] = (b4*g[1]**4+6*b3*g[1]**2*g[2]+3*b2*g[2]**2
                 +4*b2*g[1]*g[3]+b1*g[4])
    return c


def flow_jet(N, a0, a1, d):
    def rhs(a, w):
        y, j, k, l = w.reshape(4,-1)
        c = cutoff(y,N)
        f, g, h, q = [8*(j0+1)*c[j0]+(8*y-44*a)*c[j0+1] for j0 in range(4)]
        return np.concatenate((f,g*j,g*k+h*j*j,g*l+3*h*j*k+q*j**3))
    start = np.array([d,np.ones_like(d),np.zeros_like(d),np.zeros_like(d)]).ravel()
    sol = solve_ivp(rhs,(a0,a1),start,method="DOP853",rtol=2e-12,atol=2e-14)
    assert sol.success
    return sol.y[:,-1].reshape(4,-1)


def potential(N,t,d):
    a = np.cos(t)
    y,j,k,l = flow_jet(N,a,0.,d)
    assert j.min() > 0
    R = 4*N
    u = np.exp(-2*R*(y+R))
    p = -y+2*R*u/(1-u)
    q = y*y-1-4*R*(y+R)*u/(1-u)
    c = cutoff(d,N)
    st = 1+c[0]*(-4*d*a+22*np.cos(2*t))
    sr = c[1]*(-4*d*np.sin(t)+11*np.sin(2*t))-4*c[0]*np.sin(t)
    return q*j*j+2*p*k+l/(2*j)-(k/(2*j))**2-st-sr**2


def logwave(N,t,d):
    y,j,_,_ = flow_jet(N,np.cos(t),0.,d)
    R = 4*N
    logf = -y*y/2+np.log1p(-np.exp(-2*R*(R+y)))
    return logf+np.log(j)/2+1j*(t+cutoff(d,N)[0]*(-4*d*np.sin(t)+11*np.sin(2*t)))



def diagnostics(N):
    # Test inverse, variational equation and logarithmic PDE residual via finite differences.
    d = N*np.concatenate((np.linspace(-3.01,-1.99,73),
                          np.linspace(1.99,3.01,73)))
    d = np.concatenate((d,np.linspace(-11,11,45)))
    residual = 0.
    inverse = 0.
    tangent = 0.
    least = np.inf
    least_buffer = np.inf
    for t in (0.,0.7,np.pi/2,2.4,np.pi,4.0,5.4):
        a = np.cos(t)
        y,j,_,_ = flow_jet(N,a,0.,d)
        ret,ij,_,_ = flow_jet(N,0.,a,y)
        inverse = max(inverse,np.max(abs(ret-d)))
        tangent = max(tangent,np.max(abs(ij*j-1)))
        v = potential(N,t,d)
        least = min(least,np.min(v))
        least_buffer = min(least_buffer,np.min(v[abs(d)>N]))
        h = .0005*N
        k = .0008
        space = np.array([logwave(N,t,d+h*i) for i in (-2,-1,0,1,2)])
        times = np.array([logwave(N,t+i*k,d) for i in (-2,-1,1,2)])
        coeff = np.array([1.,-8.,8.,-1.])
        r = (coeff@space[[0,1,3,4]])/(12*h)
        rr = np.array([-1.,16.,-30.,16.,-1.])@space/(12*h*h)
        dt = (coeff@times)/(12*k)
        err = np.max(abs(1j*dt+rr+r*r-v)/(1+abs(v)))
        residual = max(residual,err)
    print("N",N,"samples",len(d)*7,"min V",least,"min V buffer",least_buffer)
    print("roundtrip",inverse,"Jacobian product drift",tangent,
          "logarithmic PDE scaled residual",residual)
    assert inverse < 1.e-6 and tangent < 1.e-6
    assert least > 3.99 and least_buffer > N
    assert residual < 1.e-4


if __name__ == "__main__":
    print(datetime.now(timezone.utc).isoformat(),"numpy",np.__version__,"scipy",scipy.__version__)
    for scale in (256,1024):
        diagnostics(scale)
    print("finite diagnostics passed")

