import FlowProof.Profile

/-! Appendix A. Homogeneous version of the coefficient table. Substituting
x=t and y=1-t keeps the endpoints and avoids division by 1-t. -/
set_option autoImplicit false
noncomputable section
namespace FlowProof.Gain

def N (l t : ℝ) := 6*(l+6)*t + 15*(2*l-1)*t^2
def Nt (l t : ℝ) := 6*(l+6) + 30*(2*l-1)*t
def U (l t : ℝ) := N l t*(2*l+40) - (6*t+30*t^2)*den l
def V (l : ℝ) := 13*den l - 13*(l+1)*(2*l+40)
def J (l t : ℝ) :=
  t*(t-1)*(10*l^2*t + 13*l^2 - 10*l*t + 26*l - 290*t + 403)
def omega (t : ℝ) := 10*t^3*(t-1)*(2*t+3)
def W (l t : ℝ) := den l*J l t + 6*l^3*omega t
def Wt (l t : ℝ) := den l*(U l t+V l) + 6*l^3*(100*t^4+40*t^3-90*t^2)
def Dnum (l t : ℝ) := den l*V l + (den l+13*(l+1))*U l t

def table (l x y : ℝ) :=
  (5265*y^5 + 64917*x*y^4 + 160173*x^2*y^3 + 156717*x^3*y^2 + 66258*x^4*y + 10062*x^5)
  + l*(46800*y^5 + 361051*x*y^4 + 825604*x^2*y^3 + 810856*x^3*y^2 + 355104*x^4*y + 55601*x^5)
  + l^2*(105170*y^5 + 331229*x*y^4 + 527566*x^2*y^3 + 533124*x^3*y^2 + 282616*x^4*y + 50999*x^5)
  + l^3*(5200*y^5 + 15671*x*y^4 + 31804*x^2*y^3 + 45796*x^3*y^2 + 33284*x^4*y + 8221*x^5)
  + l^4*(65*y^5 + 1304*x*y^4 + 4781*x^2*y^3 + 5279*x^3*y^2 + 1826*x^4*y + 1289*x^5)
  + l^5*(28*x*y^4 + 112*x^2*y^3 + 168*x^3*y^2 + 112*x^4*y + 28*x^5)

set_option maxHeartbeats 3000000 in
/-- Exact two-variable polynomial identity after combining the two boundary terms. -/
theorem certificate (l t : ℝ) :
    Dnum l t * den l = 6*t*table l t (1-t) + (Wt l t*den l - Nt l t*W l t) := by
  unfold Dnum Wt W Nt U V J omega N den table
  ring

theorem table_pos {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) (hu : t ≤ 1) :
    0 < table l t (1-t) := by
  have hy : 0 ≤ 1-t := by linarith
  unfold table
  positivity
end FlowProof.Gain
