import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/- Erdős 962 finite certificate checker. Draft: not yet compiled.
   No external enumeration is trusted. Arbitrary certificate data are accepted only
   through checked positive divisibility witnesses and contiguous interval coverage. -/
namespace Erdos962Finite

def Good (m k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (m+i)

theorem good_mono {m a b : ℕ} (hab : a ≤ b) (h : Good m b) : Good m a := by
  intro i hi hia
  obtain ⟨p,hp,hk,hd⟩ := h i hi (hia.trans hab)
  exact ⟨p,hp,hab.trans_lt hk,hd⟩

def smoothOK (k s : ℕ) (fs : List ℕ) : Bool :=
  decide (fs.prod = s) &&
    fs.all (fun a => decide (0 < a ∧ a ≤ k))

theorem prime_dvd_small_prod {p k : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hf : ∀ x ∈ fs, 0 < x ∧ x ≤ k) (hd : p ∣ fs.prod) : p ≤ k := by
  induction fs with
  | nil =>
    have h1 : p ∣ 1 := by simpa using hd
    exact False.elim (hp.ne_one (Nat.dvd_one.mp h1))
  | cons a rest ih =>
    have ha := hf a (by simp)
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact (Nat.le_of_dvd ha.1 hd).trans ha.2
    · exact ih (fun x hx => hf x (by simp [hx])) hd

theorem smooth_sound {k s : ℕ} {fs : List ℕ}
    (ok : smoothOK k s fs = true) {p : ℕ} (hp : p.Prime) (hd : p ∣ s) : p ≤ k := by
  simp only [smoothOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  apply prime_dvd_small_prod hp fs ok.2
  rw [ok.1]
  exact hd

theorem blocked_sound {m k s : ℕ} {fs : List ℕ} (ok : smoothOK k s fs = true)
    (hm : m < s) (hs : s ≤ m+k) : ¬ Good m k := by
  intro h
  have hlo : 1 ≤ s-m := by omega
  have hhi : s-m ≤ k := by omega
  obtain ⟨p,hp,hlt,hd⟩ := h (s-m) hlo hhi
  have eq : m+(s-m)=s := by omega
  rw [eq] at hd
  exact hlt.not_ge (smooth_sound ok hp hd)

/- Row ps gives a prime divisor for m+1, ..., m+ps.length, in order. -/
def hitsOK (k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | p::ps, m => decide ((2 ≤ p ∧ Nat.minFac p = p) ∧ k < p ∧ p ∣ (m+1)) &&
      hitsOK k ps (m+1)

theorem hits_sound {k : ℕ} (ps : List ℕ) {m : ℕ}
    (ok : hitsOK k ps m = true) :
    ∀ i : ℕ, 1 ≤ i → i ≤ ps.length → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (m+i) := by
  induction ps generalizing m with
  | nil => intro i hi hlen; simp at hlen; omega
  | cons p ps ih =>
    simp only [hitsOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro i hi hlen
    by_cases eq : i=1
    · subst i
      exact ⟨p,Nat.prime_def_minFac.mpr ok.1.1,ok.1.2⟩
    · have hlo : 1 ≤ i-1 := by omega
      have hhi : i-1 ≤ ps.length := by simp at hlen; omega
      obtain ⟨q,hq,hbig,hd⟩ := ih ok.2 (i-1) hlo hhi
      have e : m+1+(i-1) = m+i := by omega
      rw [e] at hd
      exact ⟨q,hq,hbig,hd⟩

/- A positive start is certified at its own greatest K, and blocked at K+1.
   The upper certificate is one small-factor product in the K+1 window. -/
def heightOK (base m K : ℕ) (ps : List ℕ) (s : ℕ) (fs : List ℕ) : Bool :=
  decide (base ≤ K ∧ ps.length = K ∧ m < s ∧ s ≤ m+(K+1)) &&
    (hitsOK K ps m && smoothOK (K+1) s fs)

theorem height_sound {base m K : ℕ} {ps fs : List ℕ} {s : ℕ}
    (h : heightOK base m K ps s fs = true) :
    base ≤ K ∧ Good m K ∧ ¬ Good m (K+1) := by
  simp only [heightOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, blocked_sound h.2.2 h.1.2.2.1 h.1.2.2.2⟩
  intro i hi hK
  apply hits_sound ps h.2.1 i hi
  rw [h.1.2.1]
  exact hK

theorem height_exact {base m K k : ℕ} {ps fs : List ℕ} {s : ℕ}
    (h : heightOK base m K ps s fs = true) :
    Good m k ↔ k ≤ K := by
  obtain ⟨_, hyes, hno⟩ := height_sound h
  constructor
  · intro hg
    by_contra hn
    exact hno (good_mono (show K+1≤k by omega) hg)
  · intro hk
    exact good_mono hk hyes

inductive Piece where
  /- Consume [lo,next), by anchor s (next≤s). The explicit next permits
     truncating at a chunk endpoint, without requiring the anchor itself there. -/
  | blocked (next s : ℕ) (fs : List ℕ)
  /- Consume exactly lo, storing its exact greatest window K. -/
  | accepted (K : ℕ) (ps : List ℕ) (s : ℕ) (fs : List ℕ)

def scanOK (base hi : ℕ) : List Piece → ℕ → Bool
  | [], lo => decide (lo = hi+1)
  | .blocked next s fs :: cs, lo =>
      decide (lo ≤ hi ∧ lo < next ∧ next ≤ hi+1 ∧ next ≤ s ∧ s ≤ lo+base) &&
        (smoothOK base s fs && scanOK base hi cs next)
  | .accepted K ps s fs :: cs, lo =>
      decide (lo ≤ hi) && (heightOK base lo K ps s fs && scanOK base hi cs (lo+1))

def starts (k : ℕ) : List Piece → ℕ → Finset ℕ
  | [], _ => ∅
  | .blocked next _ _ :: cs, _ => starts k cs next
  | .accepted K _ _ _ :: cs, lo =>
      if k ≤ K then insert lo (starts k cs (lo+1)) else starts k cs (lo+1)

theorem starts_bounds {base hi k lo : ℕ} {cs : List Piece}
    (ok : scanOK base hi cs lo = true) {m : ℕ}
    (hm : m ∈ starts k cs lo) : lo ≤ m ∧ m ≤ hi := by
  induction cs generalizing lo with
  | nil => simp [starts] at hm
  | cons c cs ih =>
    cases c with
    | blocked next s fs =>
      simp only [scanOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [starts] at hm
      have hh := ih ok.2.2 hm
      exact ⟨(Nat.le_of_lt ok.1.2.1).trans hh.1,hh.2⟩
    | accepted K ps s fs =>
      simp only [scanOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [starts] at hm
      split at hm
      · rcases Finset.mem_insert.mp hm with e | hh
        · subst m; exact ⟨le_rfl,ok.1⟩
        · exact ⟨by have h := ih ok.2.2 hh; omega, (ih ok.2.2 hh).2⟩
      · have h := ih ok.2.2 hm
        exact ⟨by omega,h.2⟩

/- This is the crucial completeness theorem: no m is skipped, even if a
   malicious generator omits candidates, lies about factorization, or truncates. -/
theorem scan_spec {base hi k lo : ℕ} {cs : List Piece}
    (ok : scanOK base hi cs lo = true) (hk : base ≤ k) {m : ℕ}
    (hlo : lo ≤ m) (hhi : m ≤ hi) :
    Good m k ↔ m ∈ starts k cs lo := by
  induction cs generalizing lo with
  | nil =>
    have h : lo=hi+1 := by simpa [scanOK] using ok
    omega
  | cons c cs ih =>
    cases c with
    | blocked next s fs =>
      simp only [scanOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [starts]
      by_cases hm : next ≤ m
      · exact ih ok.2.2 hm
      · have hm' : m < s := by have := ok.1.2.2.2.1; omega
        have hs : s ≤ m+base := by have := ok.1.2.2.2.2; omega
        have ng : ¬ Good m k := fun h =>
          blocked_sound ok.2.1 hm' hs (good_mono hk h)
        have nm : m ∉ starts k cs next := fun h =>
          hm (starts_bounds ok.2.2 h).1
        exact iff_of_false ng nm
    | accepted K ps s fs =>
      simp only [scanOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [starts]
      by_cases hm : m=lo
      · subst m
        have nm : lo ∉ starts k cs (lo+1) := fun hh => by
          have h := (starts_bounds ok.2.2 hh).1
          omega
        have hex := height_exact (k := k) ok.2.1
        by_cases hK : k≤K
        · simpa [hK,Finset.mem_insert,nm] using hex
        · simpa [hK,nm] using hex
      · have hn : lo+1≤m := by omega
        have tail := ih ok.2.2 hn
        by_cases hK : k≤K
        · simpa [hK,Finset.mem_insert,hm] using tail
        · simpa [hK] using tail

/-- Exact finite set of valid starts, once scan certificate has been checked. -/
theorem exact_filter {base N k : ℕ} {cs : List Piece}
    (ok : scanOK base N cs 0 = true) (hk : base≤k) :
    ∀ m : ℕ, (m≤N ∧ Good m k) ↔ m ∈ starts k cs 0 := by
  intro m
  constructor
  · intro h
    exact (scan_spec ok hk (Nat.zero_le m) h.1).mp h.2
  · intro hm
    have hh := starts_bounds ok hm
    exact ⟨hh.2,(scan_spec ok hk hh.1 hh.2).mpr hm⟩

/-- Monotonic upper bound + one positive witness determine the same maximal
    parameter as the original FormalConjectures Nat.findGreatest definition. -/
theorem greatest_eq_209 {cs : List Piece}
    (ok : scanOK 190 10000000 cs 0 = true)
    (h209 : starts 209 cs 0 = {9176328})
    (h210 : starts 210 cs 0 = ∅) :
    (∃ m ≤ (10000000:ℕ), Good m 209) ∧
    (∀ k > 209, ¬ ∃ m ≤ (10000000:ℕ), Good m k) ∧
    (∀ m, m≤(10000000:ℕ) ∧ Good m 209 ↔ m=9176328) := by
  have hx := exact_filter (k := 209) ok (by decide)
  have hy := exact_filter (k := 210) ok (by decide)
  rw [h209] at hx
  rw [h210] at hy
  refine ⟨?_,?_,?_⟩
  · exact ⟨9176328,(hx 9176328).mpr (by simp)⟩
  · intro k hk ⟨m,hm,hg⟩
    have bad := (hy m).mp ⟨hm,good_mono (by omega : 210≤k) hg⟩
    simpa using bad
  · intro m
    simpa using hx m

theorem original_def_equiv (n k : ℕ) :
    (∃ m≤n, Good m k) ↔
      (∃ m≤n, ∀ i ∈ Set.Icc (1:ℕ) k, ∃ p : ℕ, Nat.Prime p ∧ k<p ∧ p ∣ (m+i)) := by
  constructor <;> intro ⟨m,hm,h⟩ <;> refine ⟨m,hm,?_⟩
  · intro i hi
    exact h i hi.1 hi.2
  · intro i hlo hhi
    exact h i ⟨hlo,hhi⟩

end Erdos962Finite
