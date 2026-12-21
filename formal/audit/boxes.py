"""Untrusted natural arithmetic used only to propose the block values.

The integer rules are proved in DyadicArithmetic through DyadicBlocks.
Every chosen Taylor order is accompanied by its own verified remainder.
Floating-point estimates here only affect how many terms are suggested.
"""
from math import log2

S = 1 << 1152
Q = 1<<448
Z = (0,0,0)
ONE = (S,0,0)
V0 = (Z,Z,Z)


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1], x[2]+y[2])


def neg(x):
    return (x[1],x[0],x[2])


def mul(x,y):
    a,b,e = x
    c,d,f = y
    return ((a*c+b*d)//S, (a*d+b*c)//S, ((a+b+e)*f + (c+d)*e)//S+2)


def quo(x,n):
    return (x[0]//n,x[1]//n,x[2]//n+2)


def scale(x,n):
    return (x[0]*n,x[1]*n,x[2]*n)


def pad(x,n):
    return (x[0],x[1],x[2]+n)


def tight(x):
    return abs(x[0]-x[1])+x[2]


def box(x):
    return (max(x,0),max(-x,0),0)


def coefficients(a,b):
    d = plus(b, neg(a))
    t = scale(plus(a,b),2)
    yy = plus(scale(a,13),neg(scale(b,5)))
    yz = plus(scale(a,97),neg(scale(b,81)))
    zz = plus(scale(a,53),neg(scale(b,49)))
    return (d,t,yy,yz,zz)


def act(c,f,v):
    d,t,yy,yz,zz = c
    x,y,z = v
    return (mul(d,plus(f,neg(scale(z,87)))),
            quo(plus(plus(mul(t,x),mul(yy,y)),mul(yz,z)),2),
            quo(plus(mul(d,plus(scale(x,2),y)),mul(zz,z)),2))


def advance(a,b,h,v,n):
    c = coefficients(a,b)
    p = v
    for k in range(1,n+2):
        p = tuple(quo(x,k) for x in act(c,h if k == 1 else Z,p))
        v = tuple(plus(x,y) for x,y in zip(v,p))
    err = sum(map(sum,p))
    return tuple(pad(x,err) for x in v)


def order(h, bits):
    target = 2.0 ** (-bits)
    d = 1.
    k = 0
    while d > target:
        k += 1
        d *= h/k
    return k - 1


def data(w):
    total = sum(a+b for a,b in w["net"])
    bits = (48 if w["end"] and w["negative"] else 112) + int(18*log2(Q/total))
    rows = [(a,b,order(88*(a+b)/Q,bits)) for a,b in w["net"]]
    return rows


def play(rows,v=V0):
    for a,b,k in rows:
        v = advance(box(a<<704),box(b<<704),ONE,v,k)
    return v
