import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace LovaszMin.ConsecutivePair
open Classical

/-- Pair consecutive vertices of a half-open even-length interval. -/
def mate (a x : ℕ) : ℕ :=
  if (x-a)%2=0 then x+1 else x-1

theorem mate_spec {a b x : ℕ} (ha : a≤x) (hx : x<b) (he : (b-a)%2=0) :
    a≤mate a x ∧ mate a x<b ∧ mate a (mate a x)=x ∧
      (mate a x=x+1 ∨ x=mate a x+1) := by
  by_cases h : (x-a)%2=0
  · have hflip : ((x+1)-a)%2≠0 := by omega
    have h1 : mate a x=x+1 := by simp [mate,h]
    have h2 : mate a (x+1)=x := by simp [mate,hflip]
    refine ⟨?_,?_,?_,Or.inl h1⟩
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h1,h2]
  · have hflip : ((x-1)-a)%2=0 := by omega
    have h1 : mate a x=x-1 := by simp [mate,h]
    have h2 : mate a (x-1)=x := by
      simp [mate,hflip] <;> omega
    refine ⟨?_,?_,?_,Or.inr ?_⟩
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h1,h2]
    · rw [h1]; omega

/-- Nat-indexed partial matching on the path, defined on undeleted vertices. -/
def Valid (m r : ℕ) (f : ℕ→ℕ) (Allowed : ℕ→ℕ→Prop) : Prop :=
  ∀ x, x≤2*m → x≠r →
    f x≤2*m ∧ f x≠r ∧ f (f x)=x ∧ Allowed x (f x)

def PathEdge (x y : ℕ) : Prop := y=x+1 ∨ x=y+1

theorem even_delete {m r : ℕ} (hr : r≤2*m) (hp : r%2=0) :
    ∃ f : ℕ→ℕ, Valid m r f PathEdge := by
  let f (x : ℕ) : ℕ := if x<r then mate 0 x else mate (r+1) x
  refine ⟨f,?_⟩
  intro x hxn hxr
  by_cases hx : x<r
  · obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec (a:=0) (b:=r) (x:=x) (by omega) hx (by omega)
    have hfx : f x=mate 0 x := by simp [f,hx]
    have hfy : f (mate 0 x)=mate 0 (mate 0 x) := by simp [f,hu]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],?_⟩
    simpa [PathEdge,hfx] using hpath
  · have hlow : r+1≤x := by omega
    have hev : ((2*m+1)-(r+1))%2=0 := by omega
    obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec hlow (b:=2*m+1) (by omega) hev
    have hfx : f x=mate (r+1) x := by simp [f,hx]
    have hny : ¬mate (r+1) x<r := by omega
    have hfy : f (mate (r+1) x)=mate (r+1) (mate (r+1) x) := by simp [f,hny]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],?_⟩
    simpa [PathEdge,hfx] using hpath

def OneChord (a b x y : ℕ) : Prop :=
  PathEdge x y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)

def chordMate (a r b x : ℕ) : ℕ :=
  if x=a then b else if x=b then a else if x<a then mate 0 x
  else if x<r then mate (a+1) x else if x<b then mate (r+1) x
  else mate (b+1) x

/-- One even-even chord crossing the deleted odd vertex suffices;
all other edges follow the consecutive path. -/
theorem odd_delete_one_chord {m a r b : ℕ} (har : a<r) (hrb : r<b)
    (hbm : b≤2*m) (ha : a%2=0) (hb : b%2=0) (hr : r%2=1) :
    Valid m r (chordMate a r b) (OneChord a b) := by
  intro x hxm hxr
  by_cases hxa : x=a
  · subst x
    have hab : a≠b := by omega
    have hba : b≠a := Ne.symm hab
    have h1 : chordMate a r b a=b := by simp [chordMate]
    have h2 : chordMate a r b b=a := by simp [chordMate,hba]
    exact ⟨by rwa [h1],by rw [h1]; omega,by rw [h1,h2],Or.inr (Or.inl ⟨rfl,h1⟩)⟩
  by_cases hxb : x=b
  · subst x
    have hba : b≠a := by omega
    have h1 : chordMate a r b b=a := by simp [chordMate,hba]
    have h2 : chordMate a r b a=b := by simp [chordMate]
    exact ⟨by rw [h1]; omega,by rw [h1]; omega,by rw [h1,h2],Or.inr (Or.inr ⟨rfl,h1⟩)⟩
  by_cases hx0 : x<a
  · obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec (a:=0) (b:=a) (x:=x) (by omega) hx0 (by omega)
    have hya : mate 0 x≠a := by omega
    have hyb : mate 0 x≠b := by omega
    have hfx : chordMate a r b x=mate 0 x := by simp [chordMate,hxa,hxb,hx0]
    have hfy : chordMate a r b (mate 0 x)=mate 0 (mate 0 x) := by simp [chordMate,hya,hyb,hu]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],Or.inl ?_⟩
    simpa [PathEdge,hfx] using hpath
  by_cases hx1 : x<r
  · have hlow : a+1≤x := by omega
    have hev : (r-(a+1))%2=0 := by omega
    obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec hlow hx1 hev
    have hya : mate (a+1) x≠a := by omega
    have hyb : mate (a+1) x≠b := by omega
    have hy0 : ¬mate (a+1) x<a := by omega
    have hfx : chordMate a r b x=mate (a+1) x := by simp [chordMate,hxa,hxb,hx0,hx1]
    have hfy : chordMate a r b (mate (a+1) x)=mate (a+1) (mate (a+1) x) := by
      simp [chordMate,hya,hyb,hy0,hu]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],Or.inl ?_⟩
    simpa [PathEdge,hfx] using hpath
  by_cases hx2 : x<b
  · have hlow : r+1≤x := by omega
    have hev : (b-(r+1))%2=0 := by omega
    obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec hlow hx2 hev
    have hya : mate (r+1) x≠a := by omega
    have hyb : mate (r+1) x≠b := by omega
    have hy0 : ¬mate (r+1) x<a := by omega
    have hy1 : ¬mate (r+1) x<r := by omega
    have hfx : chordMate a r b x=mate (r+1) x := by simp [chordMate,hxa,hxb,hx0,hx1,hx2]
    have hfy : chordMate a r b (mate (r+1) x)=mate (r+1) (mate (r+1) x) := by
      simp [chordMate,hya,hyb,hy0,hy1,hu]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],Or.inl ?_⟩
    simpa [PathEdge,hfx] using hpath
  · have hlow : b+1≤x := by omega
    have hev : ((2*m+1)-(b+1))%2=0 := by omega
    obtain ⟨hl,hu,hinv,hpath⟩ := mate_spec hlow (b:=2*m+1) (by omega) hev
    have hya : mate (b+1) x≠a := by omega
    have hyb : mate (b+1) x≠b := by omega
    have hy0 : ¬mate (b+1) x<a := by omega
    have hy1 : ¬mate (b+1) x<r := by omega
    have hy2 : ¬mate (b+1) x<b := by omega
    have hfx : chordMate a r b x=mate (b+1) x := by simp [chordMate,hxa,hxb,hx0,hx1,hx2]
    have hfy : chordMate a r b (mate (b+1) x)=mate (b+1) (mate (b+1) x) := by
      simp [chordMate,hya,hyb,hy0,hy1,hy2]
    refine ⟨by rw [hfx]; omega,by rw [hfx]; omega,by rw [hfx,hfy,hinv],Or.inl ?_⟩
    simpa [PathEdge,hfx] using hpath

#print axioms mate_spec
#print axioms even_delete
#print axioms odd_delete_one_chord
end LovaszMin.ConsecutivePair

