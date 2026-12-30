import P037OrbitObs
namespace P037Orbit
variable {K : Type*} [CommRing K]
@[ext] structure FState (K : Type*) where
  x1 : K
  x2 : K
  x3 : K
  x4 : K
  x5 : K
  x6 : K
  x7 : K
  x8 : K
  x9 : K
  x10 : K
  x11 : K
  x12 : K
  x13 : K
  x14 : K
  x15 : K
  deriving DecidableEq

/-- Original map (3.11), Naurazbekova–Umirbaev arXiv:2612.39823v1. -/
def originalF (x : FState K) : FState K :=
  ⟨x.x3*x.x14, x.x3*x.x15, x.x1*x.x15-x.x2*x.x14,
   x.x6*x.x14, x.x6*x.x15, x.x4*x.x15-x.x5*x.x14,
   -x.x9*x.x13, x.x9*x.x14, x.x7*x.x14+x.x8*x.x13,
   -x.x12*x.x13,x.x12*x.x14,x.x10*x.x14+x.x11*x.x13,
   x.x3*x.x4-x.x1*x.x6,
   x.x3*x.x5-x.x2*x.x6+x.x9*x.x10-x.x7*x.x12,
   x.x9*x.x11-x.x8*x.x12⟩

def observe (x : FState K) : Obs K :=
  ⟨x.x13,x.x14,x.x15,
    x.x3*x.x4-x.x1*x.x6,
    x.x3*x.x5-x.x2*x.x6,
    x.x9*x.x10-x.x7*x.x12,
    x.x9*x.x11-x.x8*x.x12⟩
def zeroState : FState K := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
theorem observe_zero : observe (zeroState : FState K) = zeroObs := by
  ext <;> simp [observe,zeroState,zeroObs]
theorem observe_originalF (x : FState K) :
    observe (originalF x) = step (observe x) := by
  ext <;> simp [observe,originalF,step] <;> ring
theorem next_zero_of_obs_zero (x : FState K) (h : observe x=zeroObs) :
    originalF x=zeroState := by
  have h1 := congrArg Obs.a h
  have h2 := congrArg Obs.b h
  have h3 := congrArg Obs.c h
  have h4 := congrArg Obs.u h
  have h5 := congrArg Obs.v h
  have h6 := congrArg Obs.w h
  have h7 := congrArg Obs.z h
  simp [observe,zeroObs] at h1 h2 h3 h4 h5 h6 h7
  ext <;> simp [originalF,zeroState,h1,h2,h3,h4,h5,h6,h7] <;> linear_combination h5+h6

def liftInitial (r s : K) : FState K :=
  ⟨0,0,1,0,1,0,0,0,1,s,0,0,-r,1,r⟩
theorem observe_liftInitial (r s : K) :
    observe (liftInitial r s)=initial r s := by
  ext <;> simp [observe,liftInitial,initial]
end P037Orbit
