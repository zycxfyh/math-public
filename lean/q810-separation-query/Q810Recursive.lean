import Q810Caps
import Mathlib.Data.Nat.Find

/-! An actual original-distance nearest competitor attained by a single edge toggle.
The recursive input is a finite-depth certificate on actual induced subgraphs; it
does not assume the desired nearest-neighbor conclusion. -/
namespace Q810
open SimpleGraph
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

def ClosestOneToggle (G : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ edgeToggle G u v ≠ G ∧
    ∀ H : SimpleGraph V, H ≠ G →
      distance G (edgeToggle G u v) ≤ distance G H

theorem closest_of_D (G : SimpleGraph V) (hD : D G)
    (a b : V) (hab : a ≠ b) : ClosestOneToggle G := by
  classical
  let P : Nat → Prop := fun n => ∃ H : SimpleGraph V, H ≠ G ∧ distance G H = n
  have hex : ∃ n, P n := ⟨distance G (edgeToggle G a b),
    edgeToggle G a b,toggle_ne G a b hab,rfl⟩
  obtain ⟨H0,hne,hmin⟩ := Nat.find_spec hex
  obtain ⟨u,v,huv,hle⟩ := hD H0 hne
  refine ⟨u,v,huv,toggle_ne G u v huv,?_⟩
  intro H hH
  have hminle : Nat.find hex ≤ distance G H :=
    Nat.find_min' hex ⟨H,hH,rfl⟩
  calc
    _ ≤ distance G H0 := hle
    _ = Nat.find hex := hmin
    _ ≤ distance G H := hminle

/-- Finite-depth native decomposition. The leaf is empty or singleton;
the two children are actual induced subgraphs on complementary nonempty shores. -/
def SplitCertificate : (n : Nat) → {W : Type u} → [LinearOrder W] →
    [Fintype W] → SimpleGraph W → Prop
  | 0, W, _, _, _ => Subsingleton W
  | n+1, W, _, _, G => Subsingleton W ∨
      ∃ (A : Finset W) (u v : W), u ∈ A ∧ v ∉ A ∧
        (CrossComplete G A ∨ NoCross G A) ∧
        SplitCertificate n (G.induce (A : Set W)) ∧
        SplitCertificate n (G.induce (opposite A : Set W))

theorem good_of_split : (n : Nat) → {W : Type u} → [LinearOrder W] →
    [Fintype W] → (G : SimpleGraph W) → SplitCertificate n G → Good G
  | 0, _, _, _, G, h => good_subsingleton G h
  | n+1, W, _, _, G, h => by
      change Subsingleton W ∨ _ at h
      rcases h with hs | ⟨A,a,b,ha,hb,hcross,hleft,hright⟩
      · exact good_subsingleton G hs
      · have hA := good_of_split n (G.induce (A : Set W)) hleft
        have hB := good_of_split n (G.induce (opposite A : Set W)) hright
        rcases hcross with hj | hu
        · exact good_join G A hj hA hB a b ha hb
        · exact good_union G A hu hA hB a b ha hb

theorem original_closest_on_recursive_family (G : SimpleGraph V) (n : Nat)
    (h : SplitCertificate n G) (a b : V) (hab : a ≠ b) :
    ∃ u v : V, u ≠ v ∧
      edgeToggle G u v ≠ G ∧
      ((edgeToggle G u v).Adj u v ↔ ¬ G.Adj u v) ∧
      (∀ x y : V, ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) →
        ((edgeToggle G u v).Adj x y ↔ G.Adj x y)) ∧
      ∀ H : SimpleGraph V, H ≠ G → distance G (edgeToggle G u v) ≤ distance G H := by
  obtain ⟨u,v,huv,hne,hmin⟩ := closest_of_D G (good_of_split n G h).1 a b hab
  exact ⟨u,v,huv,hne,toggle_adj G u v huv,toggle_other G u v,hmin⟩

/-- The original question has no distinct competitor on an empty/singleton label set. -/
theorem no_closest_subsingleton (G : SimpleGraph V) (h : Subsingleton V) :
    ¬ ClosestOneToggle G := by
  rintro ⟨u,v,huv,_,_⟩
  exact huv (h.elim u v)

/-- Dropping the distinct-competitor guard makes the minimization impossible,
including on a nontrivial recursive graph. -/
theorem no_closest_including_self (G : SimpleGraph V) :
    ¬ ∃ u v : V, u ≠ v ∧
      ∀ H : SimpleGraph V, distance G (edgeToggle G u v) ≤ distance G H := by
  rintro ⟨u,v,huv,h⟩
  have hp := distance_pos_of_ne (toggle_ne G u v huv).symm
  have hz : mismatches G G = ∅ := by
    ext q
    simp
  have hs := h G
  have hd : distance G G = 0 := by simp [distance,hz]
  omega

end Q810
