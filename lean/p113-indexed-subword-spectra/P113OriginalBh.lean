import P113TermBridge
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Candidate: actual Zhuk algebra B_h, Definition 1, and precisely
A.8(1)--(3) needed for effective small-deck term obstructions.
No supernilpotency or CSP theorem is asserted here. -/
namespace P113Ternary
namespace OriginalBh

abbrev B (h : ℕ) := ZMod (2^h) × (Fin h → ZMod 2)

variable {h : ℕ}

local instance powerNeZero : NeZero (2^h) := ⟨pow_ne_zero h (by decide : (2:ℕ)≠0)⟩

/-- The valuation in the actual definition, capped at h, computed on the
canonical residue representative. -/
def nu (u : ZMod (2^h)) : ℕ := Nat.findGreatest (fun j=>2^j∣u.val) h

theorem nu_le (u : ZMod (2^h)) : nu u≤h := Nat.findGreatest_le h

theorem nu_dvd (u : ZMod (2^h)) : 2^(nu u)∣u.val := by
  exact Nat.findGreatest_spec (P:=fun j=>2^j∣u.val) (m:=0) (Nat.zero_le h) (by simp)

@[simp] theorem nu_zero : nu (0 : ZMod (2^h))=h := by
  apply Nat.findGreatest_eq
  simp

theorem nu_eq_height (u : ZMod (2^h)) : nu u=h ↔ u=0 := by
  constructor
  · intro he
    have hh := nu_dvd u
    rw [he,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (ZMod.val_lt u)] at hh
    exact (ZMod.val_eq_zero u).mp hh
  · rintro rfl
    exact nu_zero

def g (u : ZMod (2^h)) (i : Fin h) : ZMod 2 := if i.val=nu u then 1 else 0

@[simp] theorem g_zero : g (0 : ZMod (2^h))=0 := by
  funext i
  have hn : i.val≠h := ne_of_lt i.isLt
  simp [g,hn]

def sigma (x : B h) : B h := (x.1,fun i=>x.2 i+g x.1 i)

theorem bit_twice (x : ZMod 2) : x+x=0 := by
  rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem sigma_involutive (x : B h) : sigma (sigma x)=x := by
  apply Prod.ext
  · rfl
  · funext i
    change x.2 i+g x.1 i+g x.1 i=x.2 i
    rw [add_assoc,bit_twice,add_zero]

theorem fixed_iff (x : B h) : sigma x=x ↔ x.1=0 := by
  constructor
  · intro hh
    by_contra hn
    have hn' : nu x.1<h := lt_of_le_of_ne (nu_le x.1)
      (fun he=>hn ((nu_eq_height x.1).mp he))
    let i : Fin h := ⟨nu x.1,hn'⟩
    have he := congrFun (congrArg Prod.snd hh) i
    change x.2 i+g x.1 i=x.2 i at he
    have hz : g x.1 i=0 := add_left_cancel (he.trans (add_zero _).symm)
    have ho : g x.1 i=1 := by simp [g,i]
    exact one_ne_zero (ho.symm.trans hz)
  · intro hh
    apply Prod.ext
    · rfl
    · funext i
      have hg : g x.1 i=0 := by rw [hh,g_zero]; rfl
      change x.2 i+g x.1 i=x.2 i
      rw [hg,add_zero]

def first (x y z : B h) : ZMod (2^h) := x.1-y.1+z.1

def level (x y z : B h) : ℕ := min (nu x.1) (min (nu y.1) (nu z.1))

def bit (x : B h) (e : ℕ) : ZMod 2 :=
  if he:e<h then x.2 ⟨e,he⟩ else 0

/-- First minimal input, as in the original (bit is zero at height h). -/
def etaAt (x y z : B h) (e : ℕ) : ZMod 2 :=
  if nu x.1=e then bit x e else if nu y.1=e then bit y e else bit z e

def eta (x y z : B h) := etaAt x y z (level x y z)

def delta (x y z : B h) (i : Fin h) : ZMod 2 :=
  g (first x y z) i+g x.1 i+g y.1 i+g z.1 i

def m (x y z : B h) : B h :=
  (first x y z,fun i=>x.2 i+y.2 i+z.2 i+eta x y z*delta x y z i)

theorem bit_flip {x : B h} {e : ℕ} (he:e<h) (hx:nu x.1=e) :
    bit (sigma x) e=bit x e+1 := by
  simp [bit,sigma,g,he,hx]

theorem eta_flip (x y z : B h) (he : level x y z<h) :
    eta (sigma x) (sigma y) (sigma z)=eta x y z+1 := by
  let e := level x y z
  change etaAt (sigma x) (sigma y) (sigma z) e=etaAt x y z e+1
  unfold etaAt
  change (if nu x.1=e then bit (sigma x) e else
      if nu y.1=e then bit (sigma y) e else bit (sigma z) e)=_
  by_cases hx:nu x.1=e
  · simpa [hx] using bit_flip (x:=x) he hx
  by_cases hy:nu y.1=e
  · simpa [hx,hy] using bit_flip (x:=y) he hy
  have hz : nu z.1=e := by dsimp [e,level] at hx hy ⊢; omega
  simpa [hx,hy] using bit_flip (x:=z) he hz

theorem sigma_commutes (x y z : B h) :
    m (sigma x) (sigma y) (sigma z)=sigma (m x y z) := by
  apply Prod.ext
  · rfl
  · funext i
    change (x.2 i+g x.1 i)+(y.2 i+g y.1 i)+(z.2 i+g z.1 i)+
      eta (sigma x) (sigma y) (sigma z)*delta x y z i =
      (x.2 i+y.2 i+z.2 i+eta x y z*delta x y z i)+g (first x y z) i
    by_cases he:level x y z<h
    · rw [eta_flip x y z he]
      unfold delta
      calc
        _ = (x.2 i+y.2 i+z.2 i+eta x y z*
            (g (first x y z) i+g x.1 i+g y.1 i+g z.1 i))+g (first x y z) i+
            2*(g x.1 i+g y.1 i+g z.1 i) := by ring
        _ = _ := by rw [show (2:ZMod 2)=0 by decide,zero_mul,add_zero]
    · have hx : nu x.1=h := by have h' := nu_le x.1; unfold level at he; omega
      have hy : nu y.1=h := by have h' := nu_le y.1; unfold level at he; omega
      have hz : nu z.1=h := by have h' := nu_le z.1; unfold level at he; omega
      have hx0 := (nu_eq_height x.1).mp hx
      have hy0 := (nu_eq_height y.1).mp hy
      have hz0 := (nu_eq_height z.1).mp hz
      have hf : first x y z=0 := by simp [first,hx0,hy0,hz0]
      have hxg : g x.1 i=0 := by rw [hx0,g_zero]; rfl
      have hyg : g y.1 i=0 := by rw [hy0,g_zero]; rfl
      have hzg : g z.1 i=0 := by rw [hz0,g_zero]; rfl
      have hfg : g (first x y z) i=0 := by rw [hf,g_zero]; rfl
      simp [delta,hxg,hyg,hzg,hfg]

theorem maltsev_left (x y : B h) : m x x y=y := by
  apply Prod.ext
  · simp [m,first]
  · funext i
    have hf : first x x y=y.1 := by simp [first]
    have hd : delta x x y i=0 := by
      rw [delta,hf]
      calc
        _ = (g x.1 i+g x.1 i)+(g y.1 i+g y.1 i) := by ring
        _ = 0 := by rw [bit_twice,bit_twice,zero_add]
    simp [m,hd,bit_twice]

theorem maltsev_right (x y : B h) : m y x x=y := by
  apply Prod.ext
  · simp [m,first]
  · funext i
    have hf : first y x x=y.1 := by simp [first]
    have hd : delta y x x i=0 := by
      rw [delta,hf]
      calc
        _ = (g x.1 i+g x.1 i)+(g y.1 i+g y.1 i) := by ring
        _ = 0 := by rw [bit_twice,bit_twice,zero_add]
    change y.2 i+x.2 i+x.2 i+eta y x x*delta y x x i=y.2 i
    rw [hd,mul_zero,add_zero,add_assoc,bit_twice,add_zero]

def eX : B h := (1,0)
def eY : B h := sigma eX
def eO : B h := (0,0)

def pick : Letter→B h
  | .x => eX
  | .y => eY
  | .o => eO

def model : ProjectionModel (B h) (2^h) where
  m := m
  sigma := sigma
  pi := Prod.fst
  pick := pick
  pi_m := fun _ _ _=>rfl
  commutes := sigma_commutes
  fixed_zero := fun x hx=>(fixed_iff x).mp hx
  pi_pick := fun a=>by cases a <;> rfl
  pick_flip := fun a=>by
    cases a
    · rfl
    · exact (sigma_involutive eX).symm
    · exact ((fixed_iff eO).mpr rfl).symm

end OriginalBh
end P113Ternary
