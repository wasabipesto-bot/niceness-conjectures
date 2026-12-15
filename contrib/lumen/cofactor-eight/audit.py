"""Rational scalar checks. The lower endpoints are used for all decreasing errors."""
from fractions import Fraction as F
P = 200000000
m,b=8*P,8*P+1
T=F('.2999')*P
L,U=F('3.14'),F(22,7)
edge=F(8,b**3)
assert F('.5999')*P+1029 < F('.6')*P
assert (F('.5999')*P-6)/2>T and b/T<F('26.7')
assert 14142**2 < P and 40000**2 == m
assert F('3.141')-U**3*F('.001')**2/6>L
assert 2*b*40000/T**2+edge < F('.036')
assert (2*b/T*P/T)/14142+edge < F('.013')
assert F('.036')+15*F('.03')<F('.5')
assert F('.173')**2<F('.03') and F('4.76')**4>8**3
assert F('4.76')/(2*T*F('.173'))<F('.001')
assert 8*P/(L*T*F('.173'))<50
assert (1-F(15*50,8*P))/15>F('.06')
assert 1/(2*T*F('.06'))**2<F('1e-8')
assert 8*P/(L*T)<F('8.51')
assert sum(F(1,l*l) for l in range(1,16))<F('1.65')
assert F('.013')+F('1.65')*(F('8.51')/16)**2+F('.000001')<F('.5')
v=U*F('.3')
assert v-v**3/6+v**5/120<F('.82')
assert (F('.82')/(L*F('.2999')))**2 < F('.79')
assert F('.013')+F('.51')*F('.79')+F('.000001') < F('.5')
assert F(b,m)<F('1.001') and 2*(F('.5999')*P-7)-252>P
for e in (1,2):
    for q in (1,3,5,7):
        gap=8*(4*q*(e+8)-8*F(b,m))/P
        assert 8*F(b,m)*(e+16)/P < gap < F('.5')
for g in (4,8):
    lam=8//g
    for q in range(1,16):
        for v in range(1,16):
            if g==8 and (q not in (2,4,6) or v!=8):
                continue
            if g==4 and ((q==1 and v<5) or (q==2 and v<2)):
                continue
            assert F('.599')*P-2*lam*q*P//160 > q+2
            D=F(lam*v,160)
            miss=max(0,(g-F('.599')*v)/(2*q)+D)+F(v,P)
            assert max(2*D,miss+D)<(F('.903') if g==8 else F('.76'))
    S,R,J,V,cap,span=(('.299','.048',200,80,'.046','.903') if g==8 else
                      ('.149','.115',60,60,'.106','.76'))
    assert P*(1-F(span))-9>2*F(R)*P
    assert (F('.5999')*P-5)/lam-1 > 2*F(S)*P
    s,r=F(S)-F(1,P),F(R)-F(1,P)
    assert r-1/(2*s*V)**2-1/(4*r*J**2*s)>F(cap)
    assert F('.006249')*s*F(cap)*14142>1+F(8,14142)
assert 6**2*80**3+8*200**3<P and 15**2*(60**3+60**3)<P
assert F(1,160)-F(1,P)>F('.006249')
assert F(6,P)+F(4,14142)<F('.001')
assert F(32,14142)+F(58,P)<F('.003')
assert 16*F(14141,14142)**2 > 2
for low,eps,p0,p1 in ((1,1,'.56','.58'),(1,-1,'.10','.14'),
                     (0,1,'.10','.14'),(0,-1,'.56','.58')):
    for p in (F(p0),F(p1)):
        w=(F(3 if low else 1,4)+p/2)%1
        lo,hi=(('.02','.4') if eps==1 else ('.52','.9'))
        assert F(lo)<w-F(4,P)<w+F(4,P)<F(hi)
assert F('26.7')*F('4.76')/(L*F('.173'))<240
assert (F('.5')-F(240,m))/15>F('.03') and F('.5')-F(15*240,m)>F('.03')
assert 23/(2*T*F('.03'))**2 < F('1e-8') and 23**2>8**3
assert (1+16/T**2)**2<2*F('.708')**2
assert F('7.5')+F(15*15,8*b)<F('7.51')
assert (F('26.7')/(L*70))**2<F('.015')
u=F('.999')
assert F(m,b)>=u and 1/(2*u*(1+u))<F('.251')
z=F('1.498')
assert F('1.5')*u>z and 1/(2*L*z*(z*z-1))<F('.086')
assert 1/(2*L*u*(u*u-1/F('2.5')**2))<F('.2')
def tail(y):
    return F('.4')*(y**-3+y**-2/2)
assert 1+F('.251')+2*F('.086')+tail(F('2.5'))<F('1.5')
assert tail(F(7))<F('.006')
assert F('1.5')*m*40000/T**2+edge<F('.027')
assert 15**2*70**3+8**3*240**2<P
assert F('.027')+F('7.51')*F('.708')*F('.029')+F('.000001')<F('.245')
assert F('.3')*70/8<3 and F(15*70,8*b)<F('.005')
assert 5/(2*F('.12'))/(T/2)<F('.001')
assert F('.036')+F('.51')*(F('26.7')/(L*11))**2+F('.000001')<F('.5')
assert F('.027')+F('.51')*F('.28')+F('.000001')<F('.245')
assert 2*40000+5<F('.01')*m and F('.051')*m<F('.5999')*P-6
print('Rational endpoint checks passed.')
