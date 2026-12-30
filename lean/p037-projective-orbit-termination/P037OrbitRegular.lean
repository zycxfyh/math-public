import P037OrbitFinite
import Mathlib.Tactic.FieldSimp
namespace P037Orbit
variable {K : Type*} [Field K]
def four (u : Obs K) : Obs K := step (step (step (step u)))

theorem observe_orbit_four (x : FState K) :
    observe (orbit x 4)=four (observe x) := by
  simp [orbit,observe_originalF,four]
theorem scale_comp (a b c d : K) (u : Obs K) :
    scale a b (scale c d u)=scale (a*c) (b*d) u := by
  ext <;> simp [scale] <;> ring
theorem four_scale (k l : K) (u : Obs K) :
    four (scale k l u)=scale (k^6*l^5) (k^10*l^11) (four u) := by
  unfold four
  simp only [step_scale]
  ext <;> simp only [scale] <;> ring

/-- Actual original regular projective step, no characteristic-zero assumption. -/
theorem regular_four (r s : K) (hr : r≠0) (hs : s≠0)
    (hp : s≠1) (hm : s≠-1) :
    ∃ k l : K, k≠0 ∧ l≠0 ∧
      four (initial r s)=scale k l (initial (-r) ((s^2)⁻¹)) := by
  have hplus : 1+s≠0 := by
    intro h
    apply hm
    linear_combination h
  have hminus : 1-s≠0 := by
    intro h
    apply hp
    linear_combination -h
  let k := (1+s)^2*r*s*(1-s)
  let c := -(1+s)^6*r^4*s*(1-s)
  have hk : k≠0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hplus) hr) hs) hminus
  have hc : c≠0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hplus)) (pow_ne_zero _ hr)) hs) hminus
  refine ⟨k,c*s^2,hk,mul_ne_zero hc (pow_ne_zero _ hs),?_⟩
  unfold four
  rw [regular_four_polynomial]
  change scale k c (⟨r,1,-r,0,s^2,1,0⟩ : Obs K)=
    scale k (c*s^2) (initial (-r) ((s^2)⁻¹))
  ext <;> simp [scale,initial] <;> field_simp [hs] <;> ring

def sigmaSeq (s : K) : ℕ → K
  | 0 => s
  | n+1 => ((sigmaSeq s n)^2)⁻¹

theorem regular_blocks (x : FState K) (r s k l : K)
    (hr : r≠0) (hk : k≠0) (hl : l≠0)
    (hx : observe x=scale k l (initial r s)) :
    ∀ n, (∀ i<n, sigmaSeq s i≠0 ∧ sigmaSeq s i≠1 ∧ sigmaSeq s i≠-1) →
      ∃ r' k' l' : K, r'≠0 ∧ k'≠0 ∧ l'≠0 ∧
      observe (orbit x (4*n))=scale k' l' (initial r' (sigmaSeq s n)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨r,k,l,hr,hk,hl,by simpa [orbit,sigmaSeq] using hx⟩
  | succ n ih =>
    intro hreg
    obtain ⟨r',k',l',hr',hk',hl',he⟩ := ih
      (fun i hi => hreg i (Nat.lt_succ_of_lt hi))
    have h := hreg n (Nat.lt_succ_self n)
    obtain ⟨a,b,ha,hb,hab⟩ := regular_four r' (sigmaSeq s n) hr' h.1 h.2.1 h.2.2
    refine ⟨-r',k'^6*l'^5*a,k'^10*l'^11*b,neg_ne_zero.mpr hr',
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk') (pow_ne_zero _ hl')) ha,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hk') (pow_ne_zero _ hl')) hb,?_⟩
    rw [Nat.mul_succ,orbit_add,observe_orbit_four,he,four_scale,hab,scale_comp] <;> rfl

theorem regular_never_zero (x : FState K) (r s k l : K)
    (hr : r≠0) (hk : k≠0) (hl : l≠0)
    (hx : observe x=scale k l (initial r s))
    (hreg : ∀ n, sigmaSeq s n≠0 ∧ sigmaSeq s n≠1 ∧ sigmaSeq s n≠-1) :
    ∀ n, orbit x n≠zeroState := by
  intro n hn
  have hle : n≤4*n := by omega
  obtain ⟨r',k',l',_,hk',_,he⟩ := regular_blocks x r s k l hr hk hl hx n (fun i _=>hreg i)
  rw [← Nat.add_sub_of_le hle,orbit_add,hn,orbit_zero,observe_zero] at he
  have hb := congrArg Obs.b he
  exact hk' (by simpa [zeroObs,scale,initial] using hb.symm)
end P037Orbit
