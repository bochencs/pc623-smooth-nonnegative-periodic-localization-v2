"""Independent symbolic substitution in moving coordinates and exact rational estimates."""
from fractions import Fraction as Q
from sympy import symbols, Function, diff, sqrt, cancel, together, expand

t, y = symbols("t y", real=True)
g, const = (Function(n)(t) for n in ('g', 'c'))
W, f = (Function(n)(y) for n in ('W', 'f'))
# At any label, a single spatial component is active. The components
# farther right may contribute an arbitrary function const(t) to Phi.
w = -diff(W, y)
D = g*w
v = diff(D, t)
J = 1+diff(D, y)
A = f/sqrt(J)
Phi = const-g.diff(t)*W/2+D*v/4

def radial(u):
    return diff(u, y)/J

def time_at_r(u):
    return diff(u, t) - v*radial(u)

def check(name, expression):
    assert cancel(together(expression)) == 0, name
    print('PASS', name)

check('phase gradient', 2*radial(Phi)-v)
check('continuity in physical radius', time_at_r(A**2) + radial(2*radial(Phi)*A**2))
check('imaginary residual', time_at_r(A)/A + 2*radial(A)/A*radial(Phi)+radial(radial(Phi)))
V = f.diff(y, 2)/(f*J**2) - 2*(f.diff(y)/f)*J.diff(y)/J**3 \
    - J.diff(y, 2)/(2*J**3) + 5*J.diff(y)**2/(4*J**4) \
    - const.diff(t) + g.diff(t, 2)*W/2 - D*D.diff(t, 2)/4
check('real residual', radial(radial(A))/A-time_at_r(Phi)-radial(Phi)**2-V)

a, s, m, b = symbols("a s m b", positive=True)
integral = b*a*s-12*m*(2*a**2-1)
rem = s**2+integral/2+(b*a)**2/4-(s+b*a/4)**2-6*m
check('core and angular square', expand(rem).subs(b**2,64*m))
check('fixed physical center', ((s+2*a)**2-36*a**2).subs(s,-8*a))

N = 192
# triples are profile center, amplitude (relative to eta), upper bound
# on |second time derivative| of the scalar multiplying that profile.
pieces = [(-12,-Q(1,5),Q(12,N)),(-6,-Q(1,2),8),(0,1,8),(6,-Q(1,2),8),(12,Q(1,5),Q(12,N))]
assert all(v[0]-u[0]>=6 for u,v in zip(pieces,pieces[1:]))
for ids,area in (([1,2,3],0),([0,4],1)):
    assert sum(pieces[i][1]*5 for i in ids)==0
    assert sum(pieces[i][1]*5*(1 if pieces[i][0]>0 else Q(1,2) if pieces[i][0]==0 else 0) for i in ids)==area
assert sum(abs(c)*d*5*N for j,c,d in pieces)==80*N+24
assert max(abs(c)*d for j,c,d in pieces)==8
q = Q(11,N)
assert 8*q < Q(1,2) and 15*N+Q(1,N) <= 16*N
lower = (N*N-3)*Q(4,9)-2*16*N*8*(8*q**2)-4*(8*q**3)-1-(40*N+12)-16
assert lower>7300
print('PASS profiles, monotonicity, cutoff error, exact buffer lower bound',lower)
assert 32*N+1==6145 and -16*N+Q(1,32*N) <= -2
print('PASS support radius and start of slope comparison')

