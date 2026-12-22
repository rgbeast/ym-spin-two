"""Independent algebra and sign checks. These checks are not a QFT verifier."""
import sympy as sy

def check_barrier():
    x, y, h, A, m, c, g = sy.symbols('x y h A m c g', real=True)
    z = x + sy.I*y
    d = A-m
    X = sy.symbols('X', real=True)
    assert sy.expand(m**2 + A**2*(X**2-1) - (A*X-d)**2 - 2*A*d*(X-1)) == 0
    B = (z-sy.I*h)*sy.sinh(z)
    V = A*sy.cosh(z)-d-sy.I*2*c*z-g*B
    W = A*sy.cosh(z)-d-c*z**2
    br = x*sy.sinh(x)*sy.cos(y)+(h-y)*sy.cosh(x)*sy.sin(y)
    assert sy.simplify(sy.expand_complex(B).as_real_imag()[0] - br) == 0
    assert sy.simplify(sy.expand_complex(V-W).as_real_imag()[0]
                       - (c*(2*y+x**2-y**2)-g*br)) == 0
    assert sy.expand(W.subs({x:0,y:0})) == m
    t, s = sy.symbols('t s', positive=True)
    for n in (0, 1):
        assert sy.integrate(t**n*sy.exp(-s*t),(t,0,sy.oo)) == s**(-1-n)

def check_flux():
    """Treat the value and the 40 first derivatives as independent symmetric jets.
    Subtract the explicit divergence defects before imposing conservation."""
    xs = sy.symbols('y:4')
    ids = range(4)
    delta = sy.eye(4)
    def T(i,j):
        a,b = sorted((i,j))
        return sy.Symbol(f'T{a}{b}') + sum(xs[k]*sy.Symbol(f'd{k}T{a}{b}') for k in ids)
    tr = sum(T(i,i) for i in ids)
    def div(i):
        return sum(T(i,a).diff(xs[a]) for a in ids)
    def K(a,b,c):
        return (T(b,c).diff(xs[a])-T(a,c).diff(xs[b])
                -(delta[b,c]*tr.diff(xs[a])-delta[a,c]*tr.diff(xs[b]))/3)
    def B(a,c,b):
        return (xs[a]*T(b,c)-xs[c]*T(b,a)
                +sum(xs[d]*(delta[b,c]*T(d,a)-delta[b,a]*T(d,c)) for d in ids)
                -(xs[a]*delta[b,c]-xs[c]*delta[b,a])*tr/3)
    for b in ids:
        for c in ids:
            for a in ids:
                assert sy.expand(B(a,c,b)+B(c,a,b)) == 0
            actual = sum(B(a,c,b).diff(xs[a]) for a in ids)
            defect = -xs[c]*div(b)+delta[b,c]*sum(xs[d]*div(d) for d in ids)
            assert sy.expand(actual-2*T(b,c)-sum(xs[a]*K(a,b,c) for a in ids)-defect) == 0

def check_spin():
    p = sy.Matrix(sy.symbols('p:4'))
    metric = sy.diag(1,-1,-1,-1)
    u = (p.T*metric*p)[0]
    t = p*p.T-u*metric
    assert sy.expand((metric*t).trace()+3*u) == 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                assert sy.expand(p[i]*t[j,k]-p[j]*t[i,k]-
                    (p[i]*metric[j,k]-p[j]*metric[i,k])*(metric*t).trace()/3) == 0

def check_free_sign():
    E, s, k2, M = sy.symbols('E s k2 M', positive=True)
    C = sy.exp(-s*E)/(2*E)
    flux = ((-E**2-k2-M**2) * sy.exp(-s*E)/(2*E)**2).subs(k2, E**2-M**2)
    assert sy.simplify(flux - C.diff(s)) == 0
    assert sy.simplify(-C.diff(s) - (-1)*flux) == 0

def check_detector():
    """Verify the symbol contractions before imposing conservation.
    The diagonal reconstruction is valid even for a nonsymmetric C."""
    p = sy.Matrix(sy.symbols('p:4'))
    g = sy.diag(1,-1,-1,-1)
    P = g*p
    u = (p.T*P)[0]
    ids = range(4)
    T = sy.Matrix(4,4, lambda a,b: sy.Symbol(f't{min(a,b)}{max(a,b)}'))
    trace = (g*T).trace()
    defect = T*P
    def K(a,b,c):
        return (p[a]*T[b,c]-p[b]*T[a,c]-
                (p[a]*g[b,c]-p[b]*g[a,c])*trace/3)
    assert sy.expand(sum(K(0,i,i) for i in (1,2,3))-defect[0]) == 0
    for b in ids:
        for c in ids:
            tt = 3*u*T[b,c]+(p[b]*p[c]-u*g[b,c])*trace
            assert sy.expand(3*sum(P[a]*K(a,b,c) for a in ids)
                             -tt+3*p[b]*defect[c]) == 0
            assert sy.expand(sum(P[a]*K(b,c,a) for a in ids)
                             -p[b]*defect[c]+p[c]*defect[b]) == 0
            for a in ids:
                assert sy.expand(p[0]*K(a,b,c)-p[a]*K(0,b,c)+p[b]*K(0,a,c)) == 0
    C = sy.Matrix(3,3,sy.symbols('c:9'))
    eqs = [C.trace()]
    eqs += [C[i,j] for i in range(3) for j in range(3) if i!=j]
    eqs += [(C[i,i]-C[i,j]+C[j,i]-C[j,j])/2 for i,j in ((0,1),(1,2))]
    mat, rhs = sy.linear_eq_to_matrix(eqs,list(C))
    assert mat.rank() == 9 and rhs.is_zero_matrix

def check_free_pair():
    k = sy.Matrix(sy.symbols('k:4'))
    l = sy.Matrix(sy.symbols('l:4'))
    g = sy.diag(1,-1,-1,-1)
    M = sy.Symbol('M', positive=True)
    p = k+l
    V = g*((k.T*g*l)[0]+M**2)-k*l.T-l*k.T
    dk, dl = (k.T*g*k)[0]-M**2, (l.T*g*l)[0]-M**2
    assert (V*g*p+dk*l+dl*k).applyfunc(sy.expand).is_zero_matrix
    signal = sy.expand(p[0]*V[1,2]-p[1]*V[0,2])
    assert sy.expand(signal-(k[0]*l[1]-l[0]*k[1])*(l[2]-k[2])) == 0
    r = sy.Symbol('r', positive=True)
    assert signal.subs({l[0]:k[0],k[1]:r,k[2]:r,l[1]:-r,l[2]:-r}) == 4*k[0]*r**2
    a,b = sy.Matrix([M,*k[1:]]),sy.Matrix([M,*l[1:]])
    gram = a.dot(a)*b.dot(b)-a.dot(b)**2
    minors = sum((a[i]*b[j]-a[j]*b[i])**2 for i in range(4) for j in range(i))
    assert sy.expand(gram-minors) == 0

def check_projector():
    """Contract the four-index spin projectors against the 012 symbol."""
    g = sy.diag(1,-1,-1,-1)
    p = sy.Matrix(sy.symbols('p:4'))
    m2 = (p.T*g*p)[0]
    pi = p*p.T/m2 - g
    def spin2(a,b,c,d):
        return (pi[a,c]*pi[b,d]+pi[a,d]*pi[b,c])/2-pi[a,b]*pi[c,d]/3
    eye = sy.eye(4)
    for i,j in ((1,2), (2,3), (3,1)):
        leg = p[0]*eye[:,i] - p[i]*eye[:,0]
        other = p[0]*eye[:,j] - p[j]*eye[:,0]
        assert sy.cancel((leg.T*pi*eye[:,j])[0]) == 0
        assert sy.cancel(((leg+other).T*pi*(eye[:,i]-eye[:,j]))[0]) == 0
        total = sum(leg[a]*leg[c]*spin2(a,j,c,j) for a in (0,i) for c in (0,i))
        assert sy.cancel(total-(p[0]**2-p[i]**2)*(1+p[j]**2/m2)/2) == 0

def check_shear():
    """Check the normalization of (22)–(24) and polynomial majorants."""
    M, t, D = sy.symbols('M t D', positive=True)
    x, y, z = sy.symbols('x y z', real=True)
    E = sy.sqrt(M**2 + x**2+y**2+z**2)
    g = sy.diag(1,-1,-1,-1)
    p = sy.Matrix([E,-x,-y,-z])
    pi = p*p.T/M**2 - g
    weights = [pi[1,2]**2, (pi[1,1]*pi[2,2]+pi[1,2]**2)/2-pi[1,2]**2/3]
    numerators = [x**2*y**2, M**4/2+M**2*(x**2+y**2)/2+2*x**2*y**2/3]
    for w,n in zip(weights,numerators):
        assert sy.cancel(M**4*w-n) == 0
        bound = sy.Poly(sy.expand(2*E**4-n),M,x,y,z)
        assert all(c>=0 and all(d%2==0 for d in m) for m,c in bound.terms())
    vals = [sy.simplify((w/(2*E)).subs({x:0,y:0,z:0})) for w in weights]
    assert vals == [0,1/(4*M)]
    assert sy.exp(-t*D/3)**3 == sy.exp(-t*D)


def check_window():
    """The signed measurement cancels both quartic terms exactly."""
    x, y, z, u = sy.symbols('x y z u', real=True)
    M, t, D = sy.symbols('M t D', positive=True)
    beta = sy.symbols('beta', positive=True)
    def pair(P):
        return sy.expand((z**2-x**2)*(z**2*P(x,y,z)-x**2*P(z,y,x)))
    s = lambda a,b,c: a**2*b**2
    h = lambda a,b,c: M**4/2+M**2*(a**2+b**2)/2+2*s(a,b,c)/3
    assert pair(s) == 0
    assert sy.expand(pair(h)-(z**2-x**2)**2*(M**4+M**2*y**2)/2) == 0
    F = sy.Function('F')
    f = lambda a,b,c: F(a,b,c)
    signed = (z**2-x**2)*z**2*f(x,y,z)
    assert sy.expand(pair(f)-signed-signed.xreplace({x:z,z:x})) == 0
    assert sy.integrate(x**2*y**2,(x,-1,1),(y,-1,1),(z,-1,1))/8 == sy.Rational(1,9)
    assert sy.simplify(sy.exp(-beta*t)**4*sy.exp(-D*t/2) -
                       sy.exp(-(D/2+4*beta)*t)) == 0
    assert sy.solve(sy.Eq(D/2+4*beta,D),beta) == [D/8]
    assert sy.expand((u+4*beta).subs({u:D/2,beta:D/8})-D) == 0


def check_compact():
    """Check exact translations, the squared symbols and the swap."""
    x, y, z, u, s = sy.symbols('x y z u s', real=True, nonzero=True)
    a = sy.symbols('a', positive=True)
    p = sy.integrate(sy.exp(sy.I*s*u), (u,-a,a))/(2*a)
    d = (sy.exp(sy.I*s*a)-sy.exp(-sy.I*s*a))/(2*a)
    assert sy.simplify(p.rewrite(sy.sin) - sy.sin(s*a)/(s*a)) == 0
    assert sy.simplify(d-sy.I*s*p) == 0 and sy.limit(p,s,0) == 1
    X, Y, Z, M = sy.symbols('X Y Z M', real=True)
    bz = X**2*Y**2*(sy.I*z*Z)**2
    bx = X*(sy.I*x*X)*Y**2*Z*(sy.I*z*Z)
    w = sy.expand(2*(bz*bz.conjugate()-bx*bx.conjugate()))
    assert sy.expand(w-2*z**2*(z**2-x**2)*(X*Y*Z)**4) == 0
    for weight, out in [(x**2*y**2, 0),
                        (M**4/2+M**2*(x**2+y**2)/2 + 2*x**2*y**2/3,
                         (z**2-x**2)**2*M**2*(M**2+y**2)/2)]:
        R = w*weight
        assert sy.expand((R+R.xreplace({x:z,z:x, X:Z,Z:X}))/2-out*(X*Y*Z)**4) == 0


def check_positions():
    """Contract the reflected double curl before specializing to the axis."""
    x, y = sy.symbols('x y', real=True)
    s, a = sy.symbols('s a', positive=True)
    q = s**2 + x**2
    f, g = sy.Function('f'), sy.Function('g')
    T, N, C = f(q) + x*x*g(q), f(q)+s*s*g(q), s*x*g(q)
    reflected = T.diff(s,s) + N.diff(x,x) - 2*C.diff(s,x)
    H = s*s*(2*f(y).diff(y).subs(y,s**2)-g(s**2))
    assert sy.simplify(s*reflected.subs(x,0) - H.diff(s)) == 0
    dt = sy.sqrt(s*s-a*a)
    offset = T.subs({s:dt,x:a}, simultaneous=True)
    axis = T.subs(x,0)
    trace = axis + s*s*(offset-axis)/a**2
    assert sy.simplify(trace-N.subs(x,0)) == 0
    assert sy.simplify((s*axis).diff(s)-trace-H) == 0
    assert sy.expand((s+2)**2-4*(s+1)) == s**2


def check_one_point():
    """Compute the two diagonal projectors from their tensor formula.
    Verify both angular cancellation and the finite rotation sum."""
    M = sy.symbols('M', positive=True)
    x, y, z, r = sy.symbols('x y z r', real=True)
    E = sy.sqrt(M**2 + x**2 + y**2 + z**2)
    p = sy.Matrix([E, -x, -y, -z])
    P = p*p.T - M**2 * sy.diag(1, -1, -1, -1)

    def spin(i,j):
        return P[i,i]*P[j,j]/2 + P[i,j]**2/6

    def angular(f):
        # Uniform spherical average. Odd moments vanish by reflections.
        out = sy.S.Zero
        for a, b in sy.Poly(sy.expand(f), x, y, z).terms():
            if any(d % 2 for d in a):
                continue
            out += b*r**sum(a)*sy.prod(sy.factorial2(d-1) for d in a)/sy.factorial2(1+sum(a))
        return sy.simplify(out)

    assert angular(15*P[1,2]**2 - P[0,0]**2) == 0
    assert angular(15*x**2*y**2 - (x**2+y**2+z**2)**2) == 0
    assert sy.expand(angular(15*spin(1,2) - spin(0,0))
                     - 15*M**4/2 - 5*M**2*r**2) == 0
    terms = 0
    for u,v in [(x,y),(y,z),(z,x)]:
        terms += 3*u**2*v**2 + 2*((u+v)/sy.sqrt(2))**2*((u-v)/sy.sqrt(2))**2
    assert sy.expand(terms-P[0,0]**2) == 0


def check_charge():
    """Check the continuation sign and both oriented sides of the cut."""
    t, z, tau = sy.symbols('t z tau', real=True)
    q = sy.Function('q')
    assert sy.simplify(-sy.I*sy.diff(q(z),z).subs(z,sy.I*tau)
                       +sy.diff(q(sy.I*tau),tau)) == 0
    beta = (1-t**2)**2
    c1,c2,b,d = sy.symbols('C_minus C_plus b d')
    total = 0
    for g,left,right in ((c1+b*z+d*z**2,-1,0),(c2+z**3,0,1)):
        density = beta.diff(t)*g.subs(z,sy.I*t)+sy.I*beta*g.diff(z).subs(z,sy.I*t)
        assert sy.expand(density-(beta*g.subs(z,sy.I*t)).diff(t)) == 0
        total += sy.integrate(density,(t,left,right))
    assert sy.expand(total-(c1-c2)) == 0


def check_improvement():
    """A linear improvement is an antisymmetric divergence with zero flux."""
    ids = range(4)
    d = sy.eye(4)
    p = sy.Matrix(sy.symbols('p:4'))
    H = sy.Matrix(4,4,lambda a,c: sy.Symbol(f'h{min(a,c)}{max(a,c)}'))
    def A(c,a,b):
        return d[c,b]*p[a]-d[a,b]*p[c]
    for b in ids:
        assert sy.expand(sum(H[a,c]*A(c,a,b) for a in ids for c in ids)) == 0
        for a in ids:
            assert all(A(c,a,b) == -A(a,c,b) for c in ids)
            assert sy.expand(sum(p[c]*A(c,a,b) for c in ids)
                             -p[a]*p[b]+d[a,b]*p.dot(p)) == 0
    g = sy.diag(1,-1,-1,-1)
    u = (p.T*g*p)[0]
    I = p*p.T-g*u
    assert (I*g*p).applyfunc(sy.expand).is_zero_matrix
    assert (3*u*I+I*(g*I).trace()).applyfunc(sy.expand).is_zero_matrix
    assert I[1,2]**2 == p[1]**2*p[2]**2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Rerun Python with assertions enabled')
    print(f'SymPy {sy.__version__}')
    for check in (check_flux, check_spin, check_detector, check_projector, check_free_sign,
                  check_free_pair, check_shear, check_window, check_compact, check_positions, check_one_point, check_charge,
                  check_improvement, check_barrier):
        check()
        print(f'PASS  {check.__name__}')
