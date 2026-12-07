"""Python model of the Lean checker `lowerB` (Zalcman/Middle/Checker.lean), in exact Fractions."""
import sys, math
from fractions import Fraction as Fr
from math import comb, factorial

def coeffs(N, n):
    # p[m] for z^m: J_n partial sum, k<N: (-1)^k (z/2)^(2k+n)/(k!(n+k)!)
    p = {}
    for k in range(N):
        p[2*k+n] = Fr((-1)**k, 2**(2*k+n) * factorial(k) * factorial(n+k))
    return p

def cmul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def nrm(a):
    u, v = abs(a[0]), abs(a[1])
    M, m = max(u, v), min(u, v)
    return M + m/2

def taylor(p, z0, M):
    # c_j = sum_n p_n C(n,j) z0^(n-j)
    deg = max(p)
    pw = [(Fr(1), Fr(0))]
    for i in range(deg): pw.append(cmul(pw[-1], z0))
    cs = []
    for j in range(M+1):
        s = (Fr(0), Fr(0))
        for m_, pm in p.items():
            if m_ >= j:
                t = pw[m_-j]; c = pm*comb(m_, j)
                s = (s[0]+c*t[0], s[1]+c*t[1])
        cs.append(s)
    return cs

def majorant(p, r, rho, M):
    s = Fr(0)
    for m_, pm in p.items():
        t = (r+rho)**m_ - sum(comb(m_, j)*r**(m_-j)*rho**j for j in range(min(M, m_)+1))
        s += abs(pm)*t
    return s

def check(x0, y0, h, N, M, P0, P1):
    rho = 3*h/2
    z0 = (x0, y0)
    r = max(x0, y0) + min(x0, y0)/2
    R = r + rho
    c0 = taylor(P0, z0, M); c1 = taylor(P1, z0, M)
    tail0 = 2*(R/2)**(2*N)/(factorial(N)**2)
    tail1 = 2*(R/2)**(2*N+1)/(factorial(N)*factorial(N+1))
    e0 = sum(nrm(c0[j])*rho**j for j in range(2, M+1)) + majorant(P0, r, rho, M) + tail0
    e1 = sum(nrm(c1[j])*rho**j for j in range(2, M+1)) + majorant(P1, r, rho, M) + tail1
    a, b = c0[0], c0[1]; c, d = c1[0], c1[1]
    abar = (a[0], -a[1])
    F0 = 1 - (a[0]**2 + a[1]**2) - cmul(cmul(z0, c), abar)[0]
    z0c = cmul(z0, c)
    G = [0, 0]
    for t in (cmul((2*b[0], 2*b[1]), abar), cmul(c, abar), cmul(cmul(z0, d), abar), cmul((z0c[0], -z0c[1]), b)):
        G[0] += t[0]; G[1] += t[1]
    na, nc, nb, nd = nrm(a), nrm(c), nrm(b), nrm(d)
    eA = nb*rho + e0; eB = nd*rho + e1
    err = 2*na*e0 + eA**2 + r*nc*e0 + r*e1*na + r*eB*eA + rho*nc*eA + rho*eB*na + rho*eB*eA
    return F0 - (abs(G[0]) + abs(G[1]))*h - err
