"""Rational endpoint audit. No floating point."""
from fractions import Fraction as F
P=400000
L=F('3.14')
assert F('3.141')-F(22,7)**3*F('.001')**2/6>L
assert F('.04665')-F(2,P)>F('.04664')
assert F('.5199')-F(1,P)>F('.51989')
assert F('.2798')-F(1,P)>F('.27979')
assert F('.44')+6*F('.04665')==F('.7199')
assert 2*F('.2801')*P-35>2*F('.2798')*P
assert F('1.04')*P-4>2*F('.5199')*P
assert 10*33**3<P and 33<=F('.001')*2*P
s,r=F('.51989'),F('.27979')
assert r/2-(2/(L*s*33))**2-1/(s*P)**2-8/(L**2*r*s*33**2)>F('.133')
assert 632**2<P and F('.04664')*s*F('.133')*632/2>1
t=25
assert t**4<P and F(9,t) < 1-F(9,t)
assert 18*t**3-35>2*F('8.995')*t**3
assert F('1.5')-F(2,t**3)>F('1.499')
assert F(1,3)-F(1,P)>F('.333')
assert F('8.995')-F(1,t**3)>F('8.99')
assert F(t-1,t)>=F('.96') and F(1,2*t**3)<F('.001')
assert (2/(L*F('.333')*F('.96')))**2/t + 1/(F('.333')**2*t**7) + \
    8/(L**2*F('8.99')*F('.333')*F('.96')**2)<F('.454')
assert F('1.499')*F('.333')*(F('4.495')-F('.454'))/2>1
print('Rational endpoint audit passed.')
