"""Rational endpoint checks for PROOF.md. No floats in this file."""
from fractions import Fraction as F

P = 3603600
m = 7*P
b = m+1
T = F(m, 20)-3
pi_lo = F('3.14')
def square(x):
    return x*x

assert F('.3499')*P < T and b/T < F('20.01')
assert 3141 - F(22,7)**3/6000 > 3140  # lower bound 3.141 for pi
assert m < square(F('.004')*T)
assert 2*b/T*F('.004')+F(8,b**3) < F('.161')
assert F('.161')+13*F('.026') < F('.5')
assert F('4.31')**4 > 7**3 and F('.16')**2 < F('.026')
assert F('4.31')/(2*T*F('.16')) < F('.001')
assert F('4.31')*m/(pi_lo*T*F('.16')) < 180
assert P/(pi_lo*T*F('.16')) < 6
assert P >= 100*7*13*396 and square(F(P,5)-553) > 182*P
assert (1-F(13*180,m))/12 > F('.08')
assert F(19,1)/square(T*2*F('.08')) < F('1e-8') and 19**2 > 7**3
assert F(6*180,m) < F('.001') and 7*m/(pi_lo*T) < 45
assert square(1+294/T**2) < 7*square(F('.379'))
assert F(6*P,b) > F('.857')
assert (3-2*F('.857'))/2 + 10*F('.286')**3/12 < F('.68')
assert F('.161')+F('.68')*F('.379')+F('.000001') < F('.5')
assert sum(F(1,l*l) for l in range(1,7)) < F('1.5')
assert F('.161')+F('.379')*F(45,64)**2*F('1.5')+F('.000001') < F('.5')
assert 16*45**3+8**3*64**2 < P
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
assert F('1.5')*m/T*F('.004')+F(8,b**3) < F('.121')
assert tail(F(7)) < F('.006')
assert square(7/(2*T))+F('1.5')*F('.020')+F('.006') < F('.037')
assert F('.121')+6*F('.379')*F('.037')+F('.000001') < F('.245')
assert F(6*5,P) < F('.001') and P/(pi_lo*T) < F('.911')
assert F('.161')+F('1.5')*square(F('.911')/2)+F('.000001') < F('.5')
assert 2*(T-1) >= F('.699')*P
assert (F('.699')-24*F('.016'))*P > 12
assert 7*F('.301')/4+F('.112')+F(7,P) < F('.639')
assert (F('.249')-2*F('.122'))*P > 8
assert 144*26**3+7*40**3 < P
H,S,R = (F(x)*P-1 for x in ('.016','.349','.122'))
assert H/P > F('.0159') and S/P > F('.348') and R/P > F('.121')
assert square(P/(2*27*S)) < F('.003') and P**2/(4*R*S*40**2) < F('.004')
assert 1898**2 < P
assert F('.0159')*F('.348')*F('.114')*1898 > 1+F(8,1898)
print('Rational endpoint inequalities passed.')
