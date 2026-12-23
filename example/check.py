"""Check the constructions on all branches as affine maps on arbitrary input. Python 3."""
from itertools import product
import json
def parity_expansion(x,y,z):
    return x+y+z-(x^y)-(y^z)-(x^z)+(x^y^z)
def apply(state,word):
    x,y=state
    for gate,k in word:
        if gate=='T': x+=k
        if gate=='F': x*=(-1)**k
        if gate=='R': y+=k*x
        if gate=='L': x+=k*y
    return x,y
def extend(w,gate,k):
    inv=[(g,-a if g!='F' else a) for g,a in reversed(w)]
    return w+[(gate,k)]+inv+[(gate,-k if gate!='F' else k)]
sums=[0,0,0]
for b in product(range(2),repeat=6):
    a,c,d=[b[i]*b[i+1] for i in (0,2,4)]
    F=a*c*d
    first=[('T',a)]
    static=parity_expansion(*b[:3])*parity_expansion(*b[3:])
    flips=extend(extend(first,'F',c),'F',d)
    shear=extend(extend(first,'R',c),'L',d)
    for i,(word,multiplier) in enumerate([([('T',static)],16),(flips,4),(shear,1)]):
        # An affine map is determined by its values at the origin and basis vectors.
        for x,y in [(0,0),(1,0),(0,1)]:
            assert apply((x,y),word)==(x+multiplier*F,y)
        sums[i]+=apply((0,0),word)[0]
assert sums==[16,4,1]
print(json.dumps(dict(branches=64,translation_at_all_ones=sums,other_translations=0),indent=2))
