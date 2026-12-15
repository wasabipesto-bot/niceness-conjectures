"""Rational margins at the lower threshold in PROOF.md."""
from fractions import Fraction as F
P = 36000000
m,b = 4*P,4*P+1
Te,To = F(P,4),F('.1499')*P
L,U = F('3.14'),F(22,7)
edge = F(8,b**3)
assert F('.15')*P-80 > To and Te+72 < F('.251')*P
assert 6000**2==P and b/To < F('26.7')
assert F('3.141')-U**3*F('.001')**2/6 > L
assert F('.223')**2 < F('.05') and F('2.83')**4 > 4**3
assert F('2.83')/(2*To*F('.223')) < F('.001')
assert 2*b*6000/Te**2+edge < F('.022')
assert F('.022')+7*F('.05') < F('.5')
assert 2*P/(L*Te*F('.223')) < 12
assert b*1000 < 1001*m and 2*(140-7)>252
for e in (1,2):
    for q in (1,3,5,7):
        for t in range(1,13):
            g = 8*t*(q*(e+8)-2*F(b,m))/P
            assert 2*F(b,m)*t*(e+16)/P < g < F('.5')
assert (1-F(7*12,2*P))/7>F('.14')
assert 1/(2*Te*F('.14'))**2 < F('1e-8')
assert 2*P/(L*Te)<F('2.55')
assert F('.75')+1/(2*L)+2*F(1,b)<F('.92')
assert F('.5')+2*F(1,b)<F('.51')
assert F('.25')-1/(2*U)+2*F(1,b)<F('.11')
assert F('.022')+(F('2.55')/4)**2*(F('.92')+F('.51')/4+F('.11')/9)+F('.000001')<F('.5')
v = U*F('.251')
assert v-v**3/6+v**5/120 < F('.715')
assert (F('.715')/(L/4))**2 < F('.84')
assert F('.022')+F('.51')*F('.84')+F('.000001')<F('.5')
assert F(12,P) < F('.01') and F(15,P) < F('.01')
assert F('.29')*P-9 > 2*F('.14')*P
assert (F('.29')*P-10)/2 > 2*F('.05')*P
assert 60**3+40**3 < P
H,S,R = [F(w)*P-1 for w in ('.025','.249','.14')]
assert (P/(2*60*S))**2 < F('.002') and P**2/(4*R*S*40**2)<F('.005')
assert R/P-F('.007')>F('.13')
assert H/P*S/P*F('.13')*6000 > 1+F(8,6000)
assert H/P*(F('.05')-F(1,P))*6000 > 1+F(8,6000)
assert 2*b*12000/To**2+edge < F('.12')
assert F('1.5')*m*12000/To**2+edge < F('.09')
assert F('.12')+7*F('.05')<F('.5')
assert F('26.7')*F('2.83')/(L*F('.223'))<110
assert (F('.5')-F(110,m))/7 > F('.07')
assert F('.5')-F(7*110,m)>F('.07')
assert 8/(To*2*F('.07'))**2 < F('1e-8')
assert (1+4/To**2)**2 < 2*F('.708')**2
assert (F('26.7')/(L*70))**2 < F('.015')
u = F('.999')
assert F(m,b)>=u and 1/(2*u*(1+u)) < F('.251')
z = F('1.498')
assert F('1.5')*u > z and 1/(2*L*z*(z*z-1)) < F('.086')
assert 1/(2*L*u*(u*u-1/F('2.5')**2)) < F('.2')
def tail(y):
    return F('.4')*(y**-3+y**-2/2)
assert 1+F('.251')+2*F('.086')+tail(F('2.5')) < F('1.5')
assert tail(F(7))<F('.006')
assert 49*70**3+8**3*110**2<P
assert F('.09')+6*F('.708')*F('.029')+F('.000001') < F('.245')
assert F('.15')*70/4<3 and F(7*70,4*b)<F('.01')
assert 5/(2*F('.24'))/(To/2)<F('.001')
assert F('.12')+F('.51')*(F('26.7')/(L*11))**2+F('.000001')<F('.5')
assert F('.09')+F('.51')*F('.28')+F('.000001')<F('.245')
assert 2*12000+5<F('.01')*m and F('.051')*m < F('.3')*P-160
print('All rational margins passed.')
