"""Independent exact identities, rational sign margins and finite diagnostics for PC-623."""
from datetime import datetime, timezone
from fractions import Fraction as Q
import platform

import sympy as sy


def ident(label, expr):
    result = sy.factor(sy.cancel(sy.expand(expr)))
    assert result == 0, (label, result)
    print("identity", label, "OK")


def algebra():
    print(datetime.now(timezone.utc).isoformat(), platform.python_version(), "sympy", sy.__version__)
    r, R, k, lam = sy.symbols("r R k lam", positive=True)
    t = sy.symbols("t", real=True)
    A, S, V, Y = [sy.Function(s)(t, r) for s in ("A", "S", "V", "Y")]
    p, q = sy.symbols("p q")
    # Verify the full radial Schrödinger equation, including its sign.
    psi = A * sy.exp(sy.I * S) / r
    psi_res = sy.I*psi.diff(t) + psi.diff(r, 2) + 2/r*psi.diff(r) - V*psi
    im = (sy.diff(A**2, t)+sy.diff(2*S.diff(r)*A**2, r))/(2*A)
    re = A.diff(r, 2)-A*(S.diff(t)+S.diff(r)**2+V)
    ident("radial Schrödinger", r*sy.exp(-sy.I*S)*psi_res-re-sy.I*im)
    # Density is the pushforward of the reference by an inverse characteristic.
    v = 2*S.diff(r)
    f = sy.Function("f")
    density = f(Y)**2 * Y.diff(r)
    residual = density.diff(t) + (density*v).diff(r)
    ident("mass", residual - sy.diff((Y.diff(t)+v*Y.diff(r))*f(Y)**2, r))
    jac = Y.diff(r)
    amp = f(Y)*sy.sqrt(jac)
    ident("curvature",
          amp.diff(r, 2)/amp - sy.diff(f(r),r,2).subs(r,Y)*jac**2/f(Y)
          - 2*sy.diff(f(r),r).subs(r,Y)*jac.diff(r)/f(Y)
          - jac.diff(r,2)/(2*jac)+jac.diff(r)**2/(4*jac**2))
    chi = sy.Function("chi")(r)
    M, b = sy.symbols("M b", positive=True)
    d = r-R
    a = sy.cos(t)
    phase = lam*t+chi*(-b*d/2*sy.sin(t)+11*M*sy.sin(2*t))
    field = b*chi+(b*d-44*M*a)*chi.diff(r)
    ident("retracing", sy.expand_trig(2*phase.diff(r)-a.diff(t)*field))
    phase = phase.subs(chi,1)
    sq = (d-b*a)**2 - phase.diff(t) - phase.diff(r)**2 - (d-3*b*a/4)**2 - 6*M + lam
    ident("square", sy.expand_trig(sq).subs(b,8*sy.sqrt(M)).subs(sy.sin(t)**2,1-a**2))
    f0 = sy.exp(-(r-R)**2/2)-sy.exp(-(r+R)**2/2)
    ident("Gaussian difference", sy.expand_power_exp(sy.expand(
        f0.diff(r,2)-((r-R)**2-1)*f0+4*r*R*sy.exp(-(r+R)**2/2))))
    # Angular reduction, including the centrifugal term in every dimension.
    n, ell = sy.symbols("n ell", integer=True, positive=True)
    nu = (n-1)/2
    radial = f(r)*r**(-nu)
    lap = radial.diff(r,2)+(n-1)*radial.diff(r)/r-ell*(ell+n-2)*radial/r**2
    ident("angular reduction", sy.powsimp(sy.expand(lap*r**nu))
          - f(r).diff(r,2)+(ell+nu)*(ell+nu-1)*f(r)/r**2)
    log_der = k/r-r+R*sy.tanh(R*r)
    ident("angular reference", log_der.diff(r)+log_der**2-k*(k-1)/r**2
          - (d**2-1-2*k+2*r*R*(1-sy.tanh(R*r))+2*k*R*sy.tanh(R*r)/r))
    y = sy.symbols("y", positive=True)
    w = sy.exp(-sy.sqrt(lam)*r*y)*(y**2-1)**(k-1)
    ident("exterior integral", sy.powsimp(sy.expand(
        w.diff(r,2)-lam*w+2*k/r*w.diff(r)
        +sy.sqrt(lam)/r*sy.diff(w*(y**2-1), y))))
    c = k*(k-1)
    phi = sy.Function("phi")(r)
    ident("exterior reduction", sy.powsimp(sy.expand(
        sy.diff(r**k*phi,r,2)-(lam+c/r**2)*r**k*phi
        -r**k*(phi.diff(r,2)+2*k/r*phi.diff(r)-lam*phi))))


def budgets():
    n = 32768
    assert 4*Q(3,32)+Q(1,8) == Q(1,2)
    assert Q(32,3) < 11
    for j in range(4):
        deriv = (8*(j+1)+(24+Q(44,n))*11)*Q(11,n)**j
        bound = 307*Q(11,n)**j
        assert deriv <= bound <= (307,Q(1,8),Q(1,1000),Q(1,1000))[j]
        print("F derivative", j, "upper bound", bound)
    # For 0 <= x < 1, exp(x) <= 1/(1-x).
    assert 1/(1-Q(1,8)) < 2
    assert 2*Q(4,1000) < 1 and 2*Q(8+6,1000) < 1
    assert n-307 >= n//2 and 3*n+307+1 < 4*n
    assert 12*n+23 <= 13*n
    assert 4+(12*n+11)*Q(11,n) <= 147
    margin = (Q(n*n,4)-3)/4 - 21*n-2-147**2
    assert margin > 0
    print("V buffer lower bound", margin)
    print("exact checks passed")


if __name__ == "__main__":
    algebra()
    budgets()

