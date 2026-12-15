"""Rational endpoint checks for PROOF.md. No floats in this file."""
from fractions import Fraction as F

P = 2285715
m = 7*P
b = m+1
T = F(m, 20)-3
pi_lo = F('3.14')
def square(x):
    return x*x

assert F('.3499')*P < T and b/T < F('20.01')
assert 3141 - F(22,7)**3/6000 > 3140  # lower bound 3.141 for pi
assert m < square(F('.005001')*T)
assert 2*b/T*F('.005001')+F(8,b**3) < F('.201')
assert F('.201')+F('6.51')*F('.045') < F('.5')
assert F('4.31')**4 > 7**3 and F('.21')**2 < F('.045')
assert F('4.31')/(2*T*F('.21')) < F('.001')
assert F('4.31')*m/(pi_lo*T*F('.21')) < 132
assert P/(pi_lo*T*F('.21')) < 5
assert P >= 100*7*13*196 and square(F(P,5)-553) > 182*P
assert (1-F(13*180,m))/12 > F('.08')
assert F(19,1)/square(T*2*F('.08')) < F('1e-8') and 19**2 > 7**3
assert F(6*180,m) < F('.001') and 7*m/(pi_lo*T) < 45
assert square(1+294/T**2) < 7*square(F('.379'))
assert F(6*P,b) > F('.857')
assert (3-2*F('.857'))/2 + 10*F('.286')**3/12 < F('.68')
assert F('.201')+F('.68')*F('.379')+F('.000001') < F('.5')
assert sum(F(1,l*l) for l in range(1,7)) < F('1.5')
assert F('.201')+F('.379')*F(45,64)**2*F('1.5')+F('.000001') < F('.5')
assert 16*45**3+5**3*64**2 < P
assert F(46,m) < F('.001') and square(m/(pi_lo*46*T)) < F('.020')
assert F(m,b) >= F('.999')
u = F('.999')
assert 1/(2*u*(1+u)) < F('.251')
x = F('1.498')
assert F('1.5')*u > x and 1/(2*pi_lo*x*(x*x-1)) < F('.086')
assert 1/(2*pi_lo*u*(u*u-1/F('2.5')**2)) < F('.2')
def tail(y):
    return F('.4')*(y**-3+y**-2/2)
assert 1+F('.251')+2*F('.086')+tail(F('2.5')) < F('1.5')
assert F('1.5')*m/T*F('.005001')+F(8,b**3) < F('.151')
assert tail(F(4)) < F('.019')
assert square(7/(2*T))+F('1.5')*F('.020')+F('.019') < F('.050')
assert F('.151')+F('3.01')*F('.379')*F('.050')+F('.000001') < F('.245')
assert F(6*5,P) < F('.001') and P/(pi_lo*T) < F('.911')
assert F('.201')+F('1.5')*square(F('.911')/3)+F('.000001') < F('.5')
assert 2*(T-1) >= F('.699')*P
assert (F('.699')-24*F('.016'))*P > 12
assert 7*F('.301')/4+F('.112')+F(7,P) < F('.639')
assert (F('.249')-2*F('.124'))*P > 8
assert F(26,b) < F('.01')
assert 144*22**3+7*45**3 < P
assert F(45,P)<F('.001')
H,S,R = (F(x)*P-1 for x in ('.016','.349','.124'))
assert H/P > F('.015999') and S/P > F('.348999') and R/P > F('.123999')
assert R/P-square(P/(pi_lo*23*S))-P**2/(pi_lo**2*R*S*45**2)>F('.120')
assert 1511**2 < P
assert F('.015999')*F('.348999')*F('.120')*1511 > 1+F(8,1511)
print('Rational endpoint inequalities passed.')
