"""Build the quadtree: split a box until it is outside the region or the checker (proto.check, the
same exact arithmetic as `lowerB`) passes. Writes tree.txt (preorder, L = leaf, N = node)."""
import sys, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from proto import *
N, M, Dmax = 12, 3, 12
P0, P1 = coeffs(N, 0), coeffs(N, 1)
cnt = {'leaf': 0, 'node': 0, 'check': 0}
minlb = [None]
def go(x0, y0, h, d):
    if (x0+h)**2 + (y0+h)**2 <= Fr(49,100) or x0 + h <= y0 - h or (x0-h >= 0 and y0-h >= 0 and (x0-h)**2 + (y0-h)**2 >= 36):
        cnt['leaf'] += 1; return 'L'
    v = check(x0, y0, h, N, M, P0, P1)
    if v > 0:
        cnt['leaf'] += 1; cnt['check'] += 1
        if minlb[0] is None or v < minlb[0][0]: minlb[0] = (v, x0, y0, h)
        return 'L'
    assert d > 0
    cnt['node'] += 1
    h2 = h/2
    return 'N' + ''.join(go(x0+dx*h2, y0+dy*h2, h2, d-1) for dx in (-1,1) for dy in (-1,1))
s = go(Fr(3), Fr(3), Fr(3), Dmax)
print(cnt, float(minlb[0][0]), [str(t) for t in minlb[0][1:]], file=sys.stderr)
open('tree.txt','w').write(s)
