import LovaszFourSmall
import LovaszFourSevenPaths
import LovaszBasisPath

/- Original Matching bridge for a *normalized* seven-vertex graph.
The only finite checks concern explicit partner maps on three
fixed pairs, not graphs or solver output. All real graph hypotheses
use the already kernel-qualified LovaszMin.Matching type.
Requires the separate normalization of a high unique-matching root
to label 6 and the three M0 pairs to (0,1),(2,3),(4,5).
Candidate, not yet kernel-qualified. -/
namespace LovaszMin.FourSevenFlip

open FourSevenPaths
abbrev W := Fin 7
def root : W := 6

def emb (v : Vertex) : W := ⟨v.val, by have h := v.isLt; omega⟩
def lower (u : W) : Vertex := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩

theorem emb_injective : Function.Injective emb := by
  intro u v h
  exact Fin.ext (show u.val=v.val from congrArg (fun x : W => x.val) h)

theorem emb_ne_root : ∀ v : Vertex, emb v ≠ root := by decide +kernel
theorem emb_lower : ∀ u : W, u ≠ root → emb (lower u) = u := by decide +kernel
theorem lower_emb : ∀ v : Vertex, lower (emb v) = v := by decide +kernel

theorem emb_pair_ne {u v : Vertex} (h : pairIndex u ≠ pairIndex v) : emb u ≠ emb v :=
  fun he => h (congrArg pairIndex (emb_injective he))

theorem lower_pair_ne {u : W} {v : Vertex} (hr : u ≠ root)
    (h1 : u ≠ emb v) (h2 : u ≠ emb (mate v)) :
    pairIndex (lower u) ≠ pairIndex v := by
  intro h
  rcases (pair_eq_iff (lower u) v).mp h with he | he
  · exact h1 ((emb_lower u hr).symm.trans (congrArg emb he))
  · exact h2 ((emb_lower u hr).symm.trans (congrArg emb he))

/- Three distinct complete M0 pairs and the fixed root exhaust W. -/
set_option maxHeartbeats 800000 in
theorem cover_three_pairs :
    ∀ (s x y : Vertex), pairIndex x ≠ pairIndex s →
      pairIndex y ≠ pairIndex s → pairIndex y ≠ pairIndex x →
      ∀ u : W, u=root ∨ u=emb s ∨ u=emb (mate s) ∨
        u=emb x ∨ u=emb (mate x) ∨ u=emb y ∨ u=emb (mate y) := by
  decide +kernel

def basePairs : List (W × W) := [(0,1),(2,3),(4,5)]
def baseMate (u : W) : W := fromPairs basePairs u
theorem baseMate_root : baseMate root = root := by decide +kernel
theorem baseMate_emb : ∀ v : Vertex, baseMate (emb v) = emb (mate v) := by decide +kernel

/-- Existing involution fact from the previously checked t3 path proof
is reused. The only operation here is the elementary avoidance
consequence of an already paired endpoint. -/
theorem avoid_known {m : W → W} {u a b : W}
    (hinv : ∀ v, m (m v) = v) (h : m a = b) (hne : u ≠ b) : m u ≠ a := by
  intro he
  have hh := hinv u
  rw [he,h] at hh
  exact hne hh.symm

def transitions (m : W → W) (a : Vertex) : Tail → Prop
  | .stop => True
  | .one x => m (emb (mate a)) = emb (mate x)
  | .two x y => m (emb (mate a)) = emb (mate x) ∧ m (emb x) = emb (mate y)

structure Fits (m : W → W) (r : W) (a : Vertex) (t : Tail) : Prop where
  valid : t ∈ allTails (mate a)
  last : emb (finish (mate a) t) = r
  first : m root = emb a
  steps : transitions m a t

/-- Follow the actual alternate matching from the base deleted root.
Each step consumes another M0 pair; involutivity excludes previously
visited endpoints. At most three pairs exist, so the path must finish
at its actual deletion root. This is a constructive path extraction,
not an enumeration of near-perfect matchings. -/
theorem extract_actual_path {g : Graph 7} {r : W} (hr : r ≠ root)
    {m : W → W} (hm : Matching g (some r) m) :
    ∃ (a : Vertex) (t : Tail), Fits m r a t := by
  classical
  have hi := BasisCatalog.mate_involution hm
  have hr0 : some r ≠ some root := by
    intro h
    exact hr (Option.some.inj h)
  have hmr : m root ≠ root := matching_noFixed hm hr0
  let a := lower (m root)
  let s := mate a
  have ha : m root = emb a := (emb_lower _ hmr).symm
  have har : m (emb a) = root := by
    have h := hi root
    rw [ha] at h
    exact h
  have hsa : emb s ≠ emb a := fun h => mate_ne a (emb_injective h)
  have hms : emb (mate s) = emb a := by simp [s,mate_involutive]
  by_cases hsEnd : emb s = r
  · exact ⟨a,.stop,⟨allTails_stop s,hsEnd,ha,trivial⟩⟩
  have hsNot : some r ≠ some (emb s) := by
    intro h
    exact hsEnd (Option.some.inj h).symm
  let q := m (emb s)
  have hqr : q ≠ root := avoid_known hi ha hsa
  have hqa : q ≠ emb a := avoid_known hi har (emb_ne_root s)
  have hqs : q ≠ emb s := matching_noFixed hm hsNot
  have hqms : q ≠ emb (mate s) := by simpa [hms] using hqa
  have hqp := lower_pair_ne hqr hqs hqms
  let x := mate (lower q)
  have hxs : pairIndex x ≠ pairIndex s := by simpa [x,mate_same_pair] using hqp
  have hqx : q = emb (mate x) := by
    dsimp [x]
    rw [mate_involutive,emb_lower q hqr]
  have h1 : m (emb s) = emb (mate x) := hqx
  have h1b : m (emb (mate x)) = emb s := by
    rw [← h1,hi]
  by_cases hxEnd : emb x = r
  · exact ⟨a,.one x,⟨(allTails_one s x).mpr hxs,hxEnd,ha,h1⟩⟩
  have hxNot : some r ≠ some (emb x) := by
    intro h
    exact hxEnd (Option.some.inj h).symm
  have hx_a : emb x ≠ emb a := emb_pair_ne (by simpa [s,mate_same_pair] using hxs)
  have hx_s : emb x ≠ emb s := emb_pair_ne hxs
  have hx_mx : emb x ≠ emb (mate x) := fun h => mate_ne x (emb_injective h).symm
  let c := m (emb x)
  have hcr : c ≠ root := avoid_known hi ha hx_a
  have hca : c ≠ emb a := avoid_known hi har (emb_ne_root x)
  have hcs : c ≠ emb s := avoid_known hi h1 hx_mx
  have hcmx : c ≠ emb (mate x) := avoid_known hi h1b hx_s
  have hcx : c ≠ emb x := matching_noFixed hm hxNot
  have hcms : c ≠ emb (mate s) := by simpa [hms] using hca
  have hcp1 := lower_pair_ne hcr hcs hcms
  have hcp2 := lower_pair_ne hcr hcx hcmx
  let y := mate (lower c)
  have hys : pairIndex y ≠ pairIndex s := by simpa [y,mate_same_pair] using hcp1
  have hyx : pairIndex y ≠ pairIndex x := by simpa [y,mate_same_pair] using hcp2
  have h2 : m (emb x) = emb (mate y) := by
    change c = emb (mate y)
    dsimp [y]
    rw [mate_involutive,emb_lower c hcr]
  have h2b : m (emb (mate y)) = emb x := by
    rw [←h2,hi]
  have hyEnd : emb y = r := by
    by_contra hy
    have hyNot : some r ≠ some (emb y) := by
      intro h
      exact hy (Option.some.inj h).symm
    have hy_a : emb y ≠ emb a := emb_pair_ne (by simpa [s,mate_same_pair] using hys)
    have hy_s : emb y ≠ emb s := emb_pair_ne hys
    have hy_mx : emb y ≠ emb (mate x) := emb_pair_ne (by simpa [mate_same_pair] using hyx)
    have hy_x : emb y ≠ emb x := emb_pair_ne hyx
    have hy_my : emb y ≠ emb (mate y) := fun h => mate_ne y (emb_injective h).symm
    have eR : m (emb y) ≠ root := avoid_known hi ha hy_a
    have eA : m (emb y) ≠ emb a := avoid_known hi har (emb_ne_root y)
    have eS : m (emb y) ≠ emb s := avoid_known hi h1 hy_mx
    have eMS : m (emb y) ≠ emb (mate s) := by simpa [hms] using eA
    have eX : m (emb y) ≠ emb x := avoid_known hi h2 hy_my
    have eMX : m (emb y) ≠ emb (mate x) := avoid_known hi h1b hy_s
    have eY : m (emb y) ≠ emb y := matching_noFixed hm hyNot
    have eMY : m (emb y) ≠ emb (mate y) := avoid_known hi h2b hy_x
    rcases cover_three_pairs s x y hxs hys hyx (m (emb y)) with h|h|h|h|h|h|h
    · exact eR h
    · exact eS h
    · exact eMS h
    · exact eX h
    · exact eMX h
    · exact eY h
    · exact eMY h
  exact ⟨a,.two x y,⟨(allTails_two s x y).mpr ⟨hxs,hys,hyx⟩,hyEnd,ha,⟨h1,h2⟩⟩⟩

/-- Explicit pairs along the path, in alternating order. The mature
fromPairs function is used to construct partner maps. -/
def entryPairs (a : Vertex) (t : Tail) : List (W × W) :=
  (root,emb a) :: (match t with
    | .stop => []
    | .one x => [(emb (mate a),emb (mate x))]
    | .two x y => [(emb (mate a),emb (mate x)),(emb x,emb (mate y))])

def endpoint (a : Vertex) (t : Tail) : W := emb (finish (mate a) t)

def pathMate (a : Vertex) (t : Tail) (u : W) : W :=
  if u=endpoint a t then u else fromPairs (entryPairs a t ++ basePairs) u

/-- The visited set consists of the root and the whole fixed M0
pairs used by the path, including the terminal pair. -/
def evenCells (a : Vertex) (t : Tail) : List Vertex := mate a :: tailVertices t
def cells (a : Vertex) (t : Tail) : List W :=
  root :: (evenCells a t).flatMap (fun v => [emb v,emb (mate v)])

theorem cells_root (a : Vertex) (t : Tail) : root ∈ cells a t := by simp [cells]

theorem cells_pair (a : Vertex) (t : Tail) (v : Vertex) (hv : v ∈ evenCells a t) :
    emb v ∈ cells a t ∧ emb (mate v) ∈ cells a t := by
  constructor <;> apply List.mem_cons_of_mem
  · exact List.mem_flatMap.mpr ⟨v,hv,by simp⟩
  · exact List.mem_flatMap.mpr ⟨v,hv,by simp⟩

theorem cells_seed (a : Vertex) (t : Tail) : emb a ∈ cells a t :=
  by simpa [mate_involutive] using (cells_pair a t (mate a) (by simp [evenCells])).2

theorem cells_first (a : Vertex) (t : Tail) : emb (mate a) ∈ cells a t :=
  (cells_pair a t (mate a) (by simp [evenCells])).1

theorem cells_endpoint (a : Vertex) (t : Tail) : endpoint a t ∈ cells a t := by
  apply (cells_pair a t (finish (mate a) t) ?_).1
  cases t <;> simp [evenCells,finish,tailVertices]

theorem cells_base_closed (a : Vertex) (t : Tail) {u : W}
    (hu : u ∈ cells a t) : baseMate u ∈ cells a t := by
  change u ∈ root :: (evenCells a t).flatMap (fun v => [emb v,emb (mate v)]) at hu
  rcases List.mem_cons.mp hu with he|he
  · subst u
    rw [baseMate_root]
    exact cells_root a t
  · obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp he
    have h : u=emb v ∨ u=emb (mate v) := by simpa using hu
    rcases h with rfl|rfl
    · rw [baseMate_emb]
      exact (cells_pair a t v hv).2
    · rw [baseMate_emb,mate_involutive]
      exact (cells_pair a t v hv).1

theorem entryPairs_inside (a : Vertex) (t : Tail) (u v : W)
    (huv : (u,v) ∈ entryPairs a t) : u ∈ cells a t ∧ v ∈ cells a t := by
  cases t with
  | stop =>
    have h : u=root ∧ v=emb a := by simpa [entryPairs] using huv
    rcases h with ⟨rfl,rfl⟩
    exact ⟨cells_root _ _,cells_seed _ _⟩
  | one x =>
    have h : (u=root ∧ v=emb a) ∨ (u=emb (mate a) ∧ v=emb (mate x)) := by
      simpa [entryPairs] using huv
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨cells_root _ _,cells_seed _ _⟩
    · exact ⟨cells_first _ _,(cells_pair a (.one x) x (by simp [evenCells,tailVertices])).2⟩
  | two x y =>
    have h : (u=root ∧ v=emb a) ∨ (u=emb (mate a) ∧ v=emb (mate x)) ∨
        (u=emb x ∧ v=emb (mate y)) := by simpa [entryPairs] using huv
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨cells_root _ _,cells_seed _ _⟩
    · exact ⟨cells_first _ _,(cells_pair a (.two x y) x (by simp [evenCells,tailVertices])).2⟩
    · exact ⟨(cells_pair a (.two x y) x (by simp [evenCells,tailVertices])).1,
        (cells_pair a (.two x y) y (by simp [evenCells,tailVertices])).2⟩

theorem cells_cover (a : Vertex) (t : Tail) (u : W)
    (hu : u ∈ cells a t) (hne : u ≠ endpoint a t) :
    ∃ p q, (p,q) ∈ entryPairs a t ∧ (u=p ∨ u=q) := by
  cases t with
  | stop =>
    have h : u=root ∨ u=emb (mate a) ∨ u=emb a := by
      simpa [cells,evenCells,tailVertices,mate_involutive] using hu
    rcases h with h|h|h
    · exact ⟨root,emb a,by simp [entryPairs],Or.inl h⟩
    · exact False.elim (hne h)
    · exact ⟨root,emb a,by simp [entryPairs],Or.inr h⟩
  | one x =>
    have h : u=root ∨ u=emb (mate a) ∨ u=emb a ∨ u=emb x ∨ u=emb (mate x) := by
      simpa [cells,evenCells,tailVertices,mate_involutive] using hu
    rcases h with h|h|h|h|h
    · exact ⟨root,emb a,by simp [entryPairs],Or.inl h⟩
    · exact ⟨emb (mate a),emb (mate x),by simp [entryPairs],Or.inl h⟩
    · exact ⟨root,emb a,by simp [entryPairs],Or.inr h⟩
    · exact False.elim (hne h)
    · exact ⟨emb (mate a),emb (mate x),by simp [entryPairs],Or.inr h⟩
  | two x y =>
    have h : u=root ∨ u=emb (mate a) ∨ u=emb a ∨ u=emb x ∨ u=emb (mate x) ∨
        u=emb y ∨ u=emb (mate y) := by
      simpa [cells,evenCells,tailVertices,mate_involutive] using hu
    rcases h with h|h|h|h|h|h|h
    · exact ⟨root,emb a,by simp [entryPairs],Or.inl h⟩
    · exact ⟨emb (mate a),emb (mate x),by simp [entryPairs],Or.inl h⟩
    · exact ⟨root,emb a,by simp [entryPairs],Or.inr h⟩
    · exact ⟨emb x,emb (mate y),by simp [entryPairs],Or.inl h⟩
    · exact ⟨emb (mate a),emb (mate x),by simp [entryPairs],Or.inr h⟩
    · exact False.elim (hne h)
    · exact ⟨emb x,emb (mate y),by simp [entryPairs],Or.inr h⟩

/-- The actual alternate matching agrees both ways on every explicit
entry pair. All reverse equalities use the existing mate_involution. -/
theorem entryPairs_respects {g : Graph 7} {r : W} {m : W → W}
    (hm : Matching g (some r) m) {a : Vertex} {t : Tail}
    (hf : Fits m r a t) : respects m (entryPairs a t) := by
  have hi := BasisCatalog.mate_involution hm
  have hb : m (emb a) = root := by
    have hh := hi root
    rw [hf.first] at hh
    exact hh
  intro u v h
  cases t with
  | stop =>
    have hh : u=root ∧ v=emb a := by simpa [entryPairs] using h
    rcases hh with ⟨rfl,rfl⟩
    exact ⟨hf.first,hb⟩
  | one x =>
    have h1 : m (emb (mate a)) = emb (mate x) := hf.steps
    have h1b : m (emb (mate x)) = emb (mate a) := by rw [←h1,hi]
    have hh : (u=root ∧ v=emb a) ∨ (u=emb (mate a) ∧ v=emb (mate x)) := by
      simpa [entryPairs] using h
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hf.first,hb⟩
    · exact ⟨h1,h1b⟩
  | two x y =>
    have h1 : m (emb (mate a)) = emb (mate x) := hf.steps.1
    have h2 : m (emb x) = emb (mate y) := hf.steps.2
    have h1b : m (emb (mate x)) = emb (mate a) := by rw [←h1,hi]
    have h2b : m (emb (mate y)) = emb x := by rw [←h2,hi]
    have hh : (u=root ∧ v=emb a) ∨ (u=emb (mate a) ∧ v=emb (mate x)) ∨
        (u=emb x ∧ v=emb (mate y)) := by simpa [entryPairs] using h
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hf.first,hb⟩
    · exact ⟨h1,h1b⟩
    · exact ⟨h2,h2b⟩

theorem cells_actual_closed {g : Graph 7} {r : W} {m : W → W}
    (hm : Matching g (some r) m) {a : Vertex} {t : Tail}
    (hf : Fits m r a t) {u : W} (hu : u ∈ cells a t) : m u ∈ cells a t := by
  by_cases h : u=endpoint a t
  · have he : r=u := hf.last.symm.trans h.symm
    rw [hm.1 u (congrArg some he)]
    exact hu
  obtain ⟨p,q,hpq,hu'⟩ := cells_cover a t u hu h
  have hpart := entryPairs_respects hm hf p q hpq
  have hins := entryPairs_inside a t p q hpq
  rcases hu' with rfl|rfl
  · rw [hpart.1]
    exact hins.2
  · rw [hpart.2]
    exact hins.1

/-- No cycle decomposition is assumed. On the complement of the
visited pairs, paste the actual matching into the base matching.
Both pieces are closed under their corresponding involutions.
Uniqueness of the base deletion then forces equality outside the path. -/
theorem outside_eq_base {g : Graph 7} {r : W} {m : W → W}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q → q=baseMate)
    (hm : Matching g (some r) m) {a : Vertex} {t : Tail}
    (hf : Fits m r a t) {u : W} (hu : u ∉ cells a t) : m u = baseMate u := by
  classical
  have hi := BasisCatalog.mate_involution hm
  have hr : r ∈ cells a t := by
    have h := cells_endpoint a t
    change emb (finish (mate a) t) ∈ cells a t at h
    rw [hf.last] at h
    exact h
  have outClosed (v : W) (hv : v ∉ cells a t) : m v ∉ cells a t := by
    intro h
    have hh := cells_actual_closed hm hf h
    rw [hi] at hh
    exact hv hh
  let q : W → W := fun v => if v∈cells a t then baseMate v else m v
  have hq : Matching g (some root) q := by
    constructor
    · intro v hd
      have h : v = root := (Option.some.inj hd).symm
      subst v
      simp [q,cells_root,baseMate_root]
    · intro v hd
      by_cases hv : v∈cells a t
      · have hbclosed := cells_base_closed a t hv
        simpa [q,hv,hbclosed] using hb.2 v hd
      · have hvr : some r ≠ some v := by
          intro h
          exact hv ((Option.some.inj h) ▸ hr)
        have hmc := outClosed v hv
        have hnr : some root ≠ some (m v) := by
          intro h
          exact hmc ((Option.some.inj h) ▸ cells_root a t)
        have hm' := hm.2 v hvr
        have hp : some root ≠ some (m v) ∧ m (m v) = v ∧ g.adj v (m v) = true :=
          ⟨hnr,hm'.2.1,hm'.2.2⟩
        simpa [q,hv,hmc] using hp
  have heq := congrArg (fun f : W → W => f u) (hunique q hq)
  simpa [q,hu] using heq

/-- Algebraic facts about the existing fromPairs function; these
do not create another matching representation. -/
theorem fromPairs_append_covered {n : Nat} (p q : List (Fin n × Fin n)) (u : Fin n)
    (h : ∃ a b, (a,b) ∈ p ∧ (u=a ∨ u=b)) :
    fromPairs (p++q) u = fromPairs p u := by
  induction p with
  | nil => simp at h
  | cons z rest ih =>
    rcases z with ⟨a,b⟩
    by_cases ha : u=a
    · simp [fromPairs,ha]
    by_cases hb : u=b
    · simp [fromPairs,ha,hb]
    simp only [List.cons_append,fromPairs,if_neg ha,if_neg hb]
    apply ih
    obtain ⟨v,w,hm,hu⟩ := h
    rcases List.mem_cons.mp hm with he|he
    · have hh : v=a ∧ w=b := Prod.mk.inj he
      rcases hh with ⟨rfl,rfl⟩
      exact False.elim (hu.elim ha hb)
    · exact ⟨v,w,he,hu⟩

theorem fromPairs_append_uncovered {n : Nat} (p q : List (Fin n × Fin n)) (u : Fin n)
    (h : ¬ ∃ a b, (a,b) ∈ p ∧ (u=a ∨ u=b)) :
    fromPairs (p++q) u = fromPairs q u := by
  induction p with
  | nil => rfl
  | cons z rest ih =>
    rcases z with ⟨a,b⟩
    have ha : u≠a := fun he => h ⟨a,b,by simp,Or.inl he⟩
    have hb : u≠b := fun he => h ⟨a,b,by simp,Or.inr he⟩
    simp only [List.cons_append,fromPairs,if_neg ha,if_neg hb]
    apply ih
    rintro ⟨v,w,hm,hu⟩
    exact h ⟨v,w,List.mem_cons_of_mem _ hm,hu⟩

/-- A true matching with a different hole equals the canonical flip
of M0 along its extracted unique path, with no remaining cycle. -/
theorem actual_eq_pathMate {g : Graph 7} {r : W} {m : W → W}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q → q=baseMate)
    (hm : Matching g (some r) m) {a : Vertex} {t : Tail}
    (hf : Fits m r a t) : m = pathMate a t := by
  classical
  funext u
  by_cases he : u=endpoint a t
  · have hh : u=r := he.trans hf.last
    rw [hm.1 u (congrArg some hh.symm)]
    simp [pathMate,he]
  by_cases hc : u∈cells a t
  · have hcover := cells_cover a t u hc he
    rw [pathMate,if_neg he,fromPairs_append_covered _ _ _ hcover]
    exact (fromPairs_agrees m _ u (entryPairs_respects hm hf) hcover).symm
  · have hnocover : ¬ ∃ p q, (p,q) ∈ entryPairs a t ∧ (u=p ∨ u=q) := by
      rintro ⟨p,q,hpq,hu⟩
      have hi := entryPairs_inside a t p q hpq
      rcases hu with rfl|rfl
      · exact hc hi.1
      · exact hc hi.2
    rw [pathMate,if_neg he,fromPairs_append_uncovered _ _ _ hnocover]
    exact outside_eq_base hb hunique hm hf hc

theorem normalized_actual_decomposition {g : Graph 7} {r : W} {m : W → W}
    (hr : r ≠ root) (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q → q=baseMate)
    (hm : Matching g (some r) m) :
    ∃ (a : Vertex) (t : Tail), Fits m r a t ∧ m = pathMate a t := by
  obtain ⟨a,t,hf⟩ := extract_actual_path hr hm
  exact ⟨a,t,hf,actual_eq_pathMate hb hunique hm hf⟩

#print axioms extract_actual_path
#print axioms entryPairs_respects
#print axioms cells_actual_closed
#print axioms outside_eq_base
#print axioms actual_eq_pathMate
#print axioms normalized_actual_decomposition

end LovaszMin.FourSevenFlip
