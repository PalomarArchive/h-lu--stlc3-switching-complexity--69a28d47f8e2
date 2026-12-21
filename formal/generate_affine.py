#!/usr/bin/env python3
"""Recreate the optional Lean certificate *source*. The proof uses no Python
oracle. Every coefficient and every remainder is checked as a ring identity.

Use x,e = y-(x^2+9x^3/4-683x^4/4) instead of x,Y in Appendix B.
Recurse in ordinary total degree up to 8, with a positive e^6 term in
the minus derivative. This harmless higher-weight term gives a one-sided
bound throughout a neighborhood, including long inactive pieces.
"""
import sympy as s
from sympy import Rational as R
from pathlib import Path
x,e,w = s.symbols("x e w")
S=x**2+R(9,4)*x**3-R(683,4)*x**4
P=-e**2/4 - R(9,8)*e**3 + R(474617,2016)*e**4
def rates(p):
    z=p+w
    speed=1-87*z
    ym= x+(13*(S+e)+97*z)/2+speed*S.diff(x)
    yp= x-(5*(S+e)+81*z)/2-speed*S.diff(x)
    zm= -x-(S+e)/2+53*z/2+speed*p.diff(x)-ym*p.diff(e)
    zp= x+(S+e)/2-49*z/2-speed*p.diff(x)-yp*p.diff(e)
    return speed,ym,yp,zm,zp
def tr(p,k):
    return sum(x**i*e**j*a for (i,j),a in s.Poly(p,x,e).terms() if i+j==k)
for k in range(9):
    P=s.expand(P+s.integrate(tr(e**6-rates(P)[3].subs(w,0),k),x))
sp,ym,yp,zm,zp=[s.expand(g.subs(w,0)) for g in rates(P)]
out=[]
def lean(a):
    return str(a).replace("**","^")
def term(v,i):
    return f"{v}^{i}" if i>1 else str(v) if i else ""
def addpoly(name,p,der=False):
    parts=[]
    methods=[]
    for (i,j),a in s.Poly(p,x,e).terms()[::-1]:
        c=f"({lean(a)} : ℝ)"
        mon="*".join(z for z in (term(x,i),term(e,j)) if z)
        parts.append(c+("*("+mon+")" if mon else ""))
        ax=f"(hx.pow {i})" if i>1 else "hx"
        ae=f"(he.pow {j})" if j>1 else "he"
        db=f"({ax}.mul {ae})" if i and j else ax if i else ae
        methods.append(f"({db}.const_mul {c})" if mon else f"(hasDerivAt_const t {c})")
    def combine(v,op):
        if len(v)==1:
            return v[0]
        n=len(v)//2
        return "("+combine(v[:n],op)+op+combine(v[n:],op)+")"
    out.append(f"def {name} (x e : ℝ) : ℝ :=\n  "+combine(parts," +\n    ")+"\n")
    if der:
        out.append(f"""theorem diff_{name} {{f g : ℝ → ℝ}} {{t r s : ℝ}} (hx : HasDerivAt f r t) (he : HasDerivAt g s t) :
    HasDerivAt (fun z => {name} (f z) (g z))
      (Px (f t) (g t)*r+Pe (f t) (g t)*s) t := by
  convert {combine(methods,'.add'+chr(10)+'    ')} using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold Px Pe
  ring
""")
out.append("""import TwoShear
/-! Appendix B. A generated rational polynomial certificate with exact remainders.
Run generate_affine.py to regenerate this source. Only Lean expressions are used. -/
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
noncomputable section
namespace Switching.Two.Affine

def S (x : ℝ) := x^2+9/4*x^3-683/4*x^4
def H (x : ℝ) := 2*x+27/4*x^2-683*x^3
""")
addpoly("Px",P.diff(x))
addpoly("Pe",P.diff(e))
addpoly("P",P,True)
out.append("""def coord : Shear where
  S := S
  P := P
  H := H
  A := Px
  B := Pe
  S0 := by norm_num [S]
  P0 := by norm_num [P]
  cs := by unfold S; fun_prop
  ch := by unfold H; fun_prop
  cp := by unfold Function.uncurry P; fun_prop
  ca := by unfold Function.uncurry Px; fun_prop
  cb := by unfold Function.uncurry Pe; fun_prop
  ds := by
    intro f t r h
    convert ((h.pow 2).add ((h.pow 3).const_mul (9/4))).sub
      ((h.pow 4).const_mul (683/4)) using 1
    · rfl
    unfold H
    ring
  dp := diff_P

def den (x e : ℝ) := 1 - 87*P x e
def em (x e : ℝ) := x + (13*(S x+e)+97*P x e)/2 + den x e*H x
def ep (x e : ℝ) := x - (5*(S x+e)+81*P x e)/2 - den x e*H x
def wm (x e : ℝ) := -x-(S x+e)/2+53*P x e/2 + den x e*Px x e - em x e*Pe x e
def wp (x e : ℝ) := x+(S x+e)/2-49*P x e/2 - den x e*Px x e - ep x e*Pe x e
""")
for name,p in [('d0',(ym+yp)/2),('b0',(ym-yp)/2)]:
    out.append(f"def {name} (x : ℝ) : ℝ := "+lean(s.cancel(p.subs(e,0)/x))+"\n")
out.append("""theorem em0 (x : ℝ) : em x 0 = x*(d0 x + b0 x) := by
  unfold em S den P H d0 b0
  ring

theorem ep0 (x : ℝ) : ep x 0 = x*(d0 x - b0 x) := by
  unfold ep S den P H d0 b0
  ring
""")
coeffs=[0]*10
for (i,j),a in s.Poly(zm-e**6,x,e).terms():
    k=min(j,9)
    assert i>=9-k
    coeffs[k]+=a*x**(i-9+k)*e**(j-k)
for idx,p in enumerate(coeffs):
    addpoly("R"+str(idx),p)
def mon9(i):
    return "*".join(z for z in (term(x,9-i),term(e,i)) if z)
out.append("theorem wm_exact (x e : ℝ) : wm x e = e^6 +\n    ("+
           " +\n     ".join(f"{mon9(i)}*R{i} x e" for i in range(10))+") := by\n"+
           "  unfold wm em den S H Px Pe P "+" ".join(f"R{i}" for i in range(10))+"\n  ring\n")
zh=s.expand(zm+zp)
ss=s.expand(zh.subs(e,0))
tt=s.expand(zh.diff(e).subs(e,0))
out.append("def lift0 (x : ℝ) : ℝ := "+lean(s.cancel(ss/x**8))+"\n")
out.append("def lift1 (x : ℝ) : ℝ := "+lean(s.cancel(tt/x**5))+"\n")
addpoly("lift2",s.cancel((zh-ss-e*tt)/e**2))
out.append("""theorem sum_exact (x e : ℝ) :
    wp x e + wm x e = x^8*lift0 x + x^5*e*lift1 x + e^2*lift2 x e := by
  have h : wp x e + wm x e = 2*P x e - (2*x + 4*(S x+e) + 8*P x e)*Pe x e := by
    unfold wp wm ep em
    ring
  rw [h]
  unfold S P Pe lift0 lift1 lift2
  ring

theorem jet : lift0 0 = -369589791/1120 ∧ lift2 0 0 = 3/2 := by
  norm_num [lift0,lift2]

theorem lift_cont : Continuous lift0 ∧ Continuous lift1 ∧ Continuous (Function.uncurry lift2) := by
  unfold lift0 lift1 Function.uncurry lift2
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩
""")
out.append("theorem tail_cont :\n    "+" ∧\n    ".join("Continuous (Function.uncurry R"+str(i)+")" for i in range(10))+" := by\n  unfold Function.uncurry "+" ".join(f"R{i}" for i in range(10))+"\n  exact ⟨"+", ".join("by fun_prop" for _ in range(10))+"⟩\n")
out.append("end Switching.Two.Affine\n")
Path(__file__).with_name("TwoGraph.lean").write_text("\n".join(out))
