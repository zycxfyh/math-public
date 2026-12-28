import PowerfulBoundaryDraft

/-! UNCOMPILED draft: stream validation preserves the previous two values
    across chunk boundaries, so no AP3 can be missed at an internal splice. -/
namespace Erdos938Finite

inductive State where
  | empty
  | one (x : ℕ)
  | two (x y : ℕ)
  deriving DecidableEq

def step : State → ℕ → Option State
  | .empty, x => some (.one x)
  | .one a, x => if a<x then some (.two a x) else none
  | .two a b, x => if b<x ∧ a+x≠2*b then some (.two b x) else none

def scan : State → List ℕ → Option State
  | s, [] => some s
  | s, x::xs => (step s x).bind (fun t => scan t xs)

theorem scan_append (s : State) (xs ys : List ℕ) :
    scan s (xs++ys) = (scan s xs).bind (fun t => scan t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : step s x with
    | none => simp [scan,h]
    | some t => simpa [scan,h] using ih t

theorem scan_step_exists {s t : State} {x : ℕ} {xs : List ℕ}
    (h : scan s (x::xs)=some t) :
    ∃ s1, step s x=some s1 ∧ scan s1 xs=some t := by
  cases e : step s x with
  | none => simp [scan,e] at h
  | some s1 => exact ⟨s1,rfl,by simpa [scan,e] using h⟩

theorem step_last {s t : State} {x : ℕ} (h : step s x=some t) :
    t=.one x ∨ ∃ a, t=.two a x := by
  cases s with
  | empty =>
    exact Or.inl ((Option.some.inj (by simpa [step] using h)).symm)
  | one a =>
    by_cases e : a<x
    · exact Or.inr ⟨a,(Option.some.inj (by simpa [step,e] using h)).symm⟩
    · simp [step,e] at h
  | two a b =>
    by_cases e : b<x ∧ a+x≠2*b
    · exact Or.inr ⟨b,(Option.some.inj (by simpa [step,e] using h)).symm⟩
    · simp [step,e] at h

theorem step_pair {s t : State} {x y : ℕ}
    (last : s=.one x ∨ ∃ a,s=.two a x) (h : step s y=some t) :
    x<y ∧ t=.two x y := by
  rcases last with e | ⟨a,e⟩
  · subst s
    by_cases hxy : x<y
    · exact ⟨hxy,(Option.some.inj (by simpa [step,hxy] using h)).symm⟩
    · simp [step,hxy] at h
  · subst s
    by_cases hxy : x<y ∧ a+y≠2*x
    · exact ⟨hxy.1,(Option.some.inj (by simpa [step,hxy] using h)).symm⟩
    · simp [step,hxy] at h

theorem scan_pair {s t : State} {x y : ℕ} {post : List ℕ}
    (h : scan s (x::y::post)=some t) : x<y := by
  obtain ⟨s1,h1,hrest⟩ := scan_step_exists h
  obtain ⟨s2,h2,_⟩ := scan_step_exists hrest
  exact (step_pair (step_last h1) h2).1

theorem scan_triple {s t : State} {x y z : ℕ} {post : List ℕ}
    (h : scan s (x::y::z::post)=some t) : x+z≠2*y := by
  obtain ⟨s1,h1,hrest⟩ := scan_step_exists h
  obtain ⟨s2,h2,hrest2⟩ := scan_step_exists hrest
  obtain ⟨s3,h3,_⟩ := scan_step_exists hrest2
  have eq := (step_pair (step_last h1) h2).2
  rw [eq] at h3
  by_contra eqap
  simp [step,eqap] at h3

theorem scan_pair_at {s t : State} {pre post : List ℕ} {x y : ℕ}
    (h : scan s (pre++x::y::post)=some t) : x<y := by
  rw [scan_append] at h
  cases e : scan s pre with
  | none => simp [e] at h
  | some u => exact scan_pair (by simpa [e] using h)

theorem scan_triple_at {s t : State} {pre post : List ℕ} {x y z : ℕ}
    (h : scan s (pre++x::y::z::post)=some t) : x+z≠2*y := by
  rw [scan_append] at h
  cases e : scan s pre with
  | none => simp [e] at h
  | some u => exact scan_triple (by simpa [e] using h)

theorem pairwise_of_adjacent (xs : List ℕ)
    (h : ∀ (pre post : List ℕ) (x y : ℕ), xs=pre++x::y::post → x<y) :
    xs.Pairwise (·<·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun pre post x y e =>
      h (a::pre) post x y (by simpa using congrArg (List.cons a) e))
    apply List.pairwise_cons.mpr
    refine ⟨?_,ht⟩
    intro x hx
    cases xs with
    | nil => simp at hx
    | cons b bs =>
      have hab := h [] bs a b (by simp)
      rcases List.mem_cons.mp hx with e|hm
      · simpa [e] using hab
      · exact hab.trans ((List.pairwise_cons.mp ht).1 x hm)

theorem scan_strict {s t : State} {xs : List ℕ} (h : scan s xs=some t) :
    xs.Pairwise (·<·) := by
  apply pairwise_of_adjacent
  intro pre post x y eq
  rw [eq] at h
  exact scan_pair_at h

theorem next_head {x y : ℕ} {xs : List ℕ}
    (pw : (x::xs).Pairwise (·<·)) (hy : y∈xs)
    (gap : ∀ t∈xs, x<t → t<y → False) :
    ∃ ys,xs=y::ys := by
  cases xs with
  | nil => simp at hy
  | cons z zs =>
    by_cases e : z=y
    · subst z
      exact ⟨zs,rfl⟩
    · have hym : y∈zs := (List.mem_cons.mp hy).resolve_left (Ne.symm e)
      have hxz := (List.pairwise_cons.mp pw).1 z (by simp)
      have hzy := (List.pairwise_cons.mp (List.pairwise_cons.mp pw).2).1 y hym
      exact False.elim (gap z (by simp) hxz hzy)

/- No-between semantics are explicit, rather than claiming arbitrary AP3s.
   If x,y,z are members of the complete sorted list and no member lies between
   either consecutive pair, they occur as a literal adjacent triple. -/
theorem locate_three {xs : List ℕ} {x y z : ℕ}
    (pw : xs.Pairwise (·<·)) (hx : x∈xs) (hy : y∈xs) (hz : z∈xs)
    (hxy : x<y) (hyz : y<z)
    (nx : ∀ t∈xs, x<t → t<y → False)
    (ny : ∀ t∈xs, y<t → t<z → False) :
    ∃ pre post : List ℕ, xs=pre++x::y::z::post := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases e : a=x
    · subst a
      have hy' : y∈xs := (List.mem_cons.mp hy).resolve_left (Ne.symm (ne_of_lt hxy))
      have hz' : z∈xs := (List.mem_cons.mp hz).resolve_left (Ne.symm (ne_of_lt (hxy.trans hyz)))
      obtain ⟨ys,eq⟩ := next_head pw hy' (fun t ht => nx t (by simp [ht]))
      subst xs
      have hz'' : z∈ys := (List.mem_cons.mp hz').resolve_left (Ne.symm (ne_of_lt hyz))
      obtain ⟨zs,eq2⟩ := next_head (List.pairwise_cons.mp pw).2 hz''
        (fun t ht => ny t (by simp [ht]))
      subst ys
      exact ⟨[],zs,rfl⟩
    · have hx' : x∈xs := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      have hax := (List.pairwise_cons.mp pw).1 x hx'
      have hy' : y∈xs := (List.mem_cons.mp hy).resolve_left (by omega)
      have hz' : z∈xs := (List.mem_cons.mp hz).resolve_left (by omega)
      obtain ⟨pre,post,eq⟩ := ih (List.pairwise_cons.mp pw).2 hx' hy' hz'
        (fun t ht => nx t (by simp [ht])) (fun t ht => ny t (by simp [ht]))
      exact ⟨a::pre,post,by simpa using congrArg (List.cons a) eq⟩

def NextPowerful (x y : ℕ) : Prop :=
  Powerful x ∧ Powerful y ∧ x<y ∧ ∀ t, Powerful t → x<t → t<y → False

/-- The finite, wholly-internal consecutive-AP3 theorem. This explicitly does
    not exclude non-consecutive APs or triples crossing either endpoint. -/
theorem no_consecutive_ap_of_complete {L U : ℕ} {xs : List ℕ} {t : State}
    (complete : ∀ n, n∈xs ↔ L≤n ∧ n≤U ∧ Powerful n)
    (checked : scan .empty xs=some t) :
    ∀ x y z, L≤x → z≤U → NextPowerful x y → NextPowerful y z → x+z≠2*y := by
  intro x y z hx hz hxy hyz
  have hx' := (complete x).mpr ⟨hx,by have := hxy.2.2.1; have := hyz.2.2.1; omega,hxy.1⟩
  have hy' := (complete y).mpr ⟨by have := hxy.2.2.1; omega,by have := hyz.2.2.1; omega,hxy.2.1⟩
  have hz' := (complete z).mpr ⟨by have := hxy.2.2.1; have := hyz.2.2.1; omega,hz,hyz.2.1⟩
  obtain ⟨pre,post,eq⟩ := locate_three (scan_strict checked) hx' hy' hz'
    hxy.2.2.1 hyz.2.2.1
    (fun q hq => hxy.2.2.2 q ((complete q).mp hq).2.2)
    (fun q hq => hyz.2.2.2 q ((complete q).mp hq).2.2)
  rw [eq] at checked
  exact scan_triple_at checked

/- Chunking the *value* interval maintains both completeness and inter-chunk
   adjacency. A chunk has an independent complete enumeration proof (derived
   from PowerfulBoundaryDraft) and a checked state transition. -/
structure Chunk where
  lo : ℕ
  hi : ℕ
  points : List ℕ
  inState : State
  outState : State
  complete : ∀ n, n∈points ↔ lo≤n ∧ n≤hi ∧ Powerful n
  checked : scan inState points=some outState

def chainOK (U : ℕ) : List Chunk → ℕ → State → Bool
  | [], lo, _ => decide (lo=U+1)
  | c::cs, lo, s => decide (c.lo=lo ∧ lo≤c.hi ∧ c.hi≤U ∧ c.inState=s) &&
      chainOK U cs (c.hi+1) c.outState

def chainPoints (cs : List Chunk) : List ℕ := cs.flatMap Chunk.points

theorem chain_scan {U lo : ℕ} {s : State} {cs : List Chunk}
    (ok : chainOK U cs lo s=true) :
    ∃ out, scan s (chainPoints cs)=some out := by
  induction cs generalizing lo s with
  | nil => exact ⟨s,rfl⟩
  | cons c cs ih =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨out,hout⟩ := ih ok.2
    refine ⟨out,?_⟩
    have hin := ok.1.2.2.2
    simp only [chainPoints,List.flatMap_cons,scan_append]
    rw [←hin,c.checked]
    simpa [chainPoints] using hout

theorem chain_complete {U lo : ℕ} {s : State} {cs : List Chunk}
    (ok : chainOK U cs lo s=true) (n : ℕ) :
    n∈chainPoints cs ↔ lo≤n ∧ n≤U ∧ Powerful n := by
  induction cs generalizing lo s with
  | nil =>
    have e : lo=U+1 := by simpa [chainOK] using ok
    simp only [chainPoints,List.flatMap_nil,List.not_mem_nil,false_iff]
    omega
  | cons c cs ih =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ht := ih ok.2
    simp only [chainPoints,List.flatMap_cons,List.mem_append,c.complete]
    change (c.lo≤n ∧ n≤c.hi ∧ Powerful n) ∨ n∈chainPoints cs ↔ _
    rw [ht]
    have e := ok.1.1
    have h1 := ok.1.2.1
    have h2 := ok.1.2.2.1
    constructor
    · intro h; rcases h with h|h
      · exact ⟨by omega,by omega,h.2.2⟩
      · exact ⟨by omega,h.2.1,h.2.2⟩
    · intro h
      by_cases hcut : n≤c.hi
      · exact Or.inl ⟨by omega,hcut,h.2.2⟩
      · exact Or.inr ⟨by omega,h.2.1,h.2.2⟩

/-- Final theorem after, and only after, real proof-bearing chunks and native
    kernel validation establish chainOK and length. -/
theorem interval_certificate {cs : List Chunk}
    (ok : chainOK 10001000000000000000 cs 10000000000000000001 .empty=true)
    (count : (chainPoints cs).length=343536) :
    ∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      (∀ n,n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ Powerful n) ∧
      (∀ x y z, 10000000000000000001≤x → z≤10001000000000000000 →
         NextPowerful x y → NextPowerful y z → x+z≠2*y) := by
  obtain ⟨out,hout⟩ := chain_scan ok
  exact ⟨chainPoints cs,count,scan_strict hout,chain_complete ok,
    no_consecutive_ap_of_complete (chain_complete ok) hout⟩

-- Independent positive/negative control checks, including AP across splice.
example : scan .empty [1728,1764,1800]=none := by decide +kernel
example : scan .empty [3456,3481,3528,3600]=some (.two 3528 3600) := by decide +kernel
example : scan (.two 1728 1764) [1800]=none := by decide +kernel
example : scan .empty [1,4,4]=none := by decide +kernel
#print axioms interval_certificate
end Erdos938Finite
