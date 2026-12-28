/-
UNCOMPILED candidate. Actual alternating matching swaps in an ordered
Fin n graph; projects from and rebuilds LovaszMin.Matching (not a new
matching semantics). The only unproved structural input here is the
existence of the spanning 2/3-alternating order. It is isolated as a
hypothesis, not an axiom or a claimed theorem.
-/
import LovaszBasisCore
import LovaszBasisChord

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section
set_option linter.unusedSimpArgs false

def coord {n : ℕ} (m : Fin n → Fin n) (x : ℕ) : ℕ :=
  if h : x < n then (m ⟨x,h⟩).val else x

theorem coord_fin {n : ℕ} (m : Fin n → Fin n) (v : Fin n) :
    coord m v.val = (m v).val := by simp [coord,v.isLt]

def AdjN {n : ℕ} (g : Graph n) (a b : ℕ) : Prop :=
  ∃ ha : a < n, ∃ hb : b < n, g.adj ⟨a,ha⟩ ⟨b,hb⟩=true

theorem coord_bounded {n : ℕ} {m : Fin n → Fin n} {x : ℕ} (hx:x < n) :
    coord m x < n := by simpa [coord,hx] using (m ⟨x,hx⟩).isLt

theorem coord_invol {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n → Fin n} (hm : Matching g (some q) m) :
    ∀ x, x < n → coord m (coord m x)=x := by
  intro x hx
  let v : Fin n := ⟨x,hx⟩
  have h : m (m v)=v := by
    by_cases hd : some q=some v
    · rw [hm.1 v hd,hm.1 v hd]
    · exact (hm.2 v hd).2.1
  rw [←show v.val=x from rfl,coord_fin,coord_fin,h]

theorem coord_fixed {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n → Fin n} (hm : Matching g (some q) m) :
    ∀ x, x < n → (coord m x=x ↔ x=q.val) := by
  intro x hx
  let v : Fin n := ⟨x,hx⟩
  change coord m v.val=v.val ↔ v.val=q.val
  rw [coord_fin]
  constructor
  · intro he
    by_contra hne
    have hd : some q≠some v := by
      intro hh
      exact hne (congrArg Fin.val (Option.some.inj hh).symm)
    have hadj := (hm.2 v hd).2.2
    exact adj_ne hadj (Fin.ext he).symm
  · intro he
    have hv : v=q := Fin.ext he
    rw [hv,hm.1 q rfl]

/-- Replace a union of complete old-matching pairs by new pairs, while
keeping every outside pair. The omitted vertex cannot belong to the
support. This is the precise matching interchange operation used below. -/
theorem coord_patch {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n → Fin n} (hm : Matching g (some q) m)
    (S : ℕ → Prop) (f : ℕ → ℕ)
    (hS : ∀ x, S x → x < n)
    (hq : ¬S q.val)
    (closed : ∀ x, S x → S (coord m x))
    (fclosed : ∀ x, S x → S (f x))
    (finvol : ∀ x, S x → f (f x)=x)
    (fedge : ∀ x, S x → AdjN g x (f x)) :
    ∃ m' : Fin n → Fin n, Matching g (some q) m' ∧
      ∀ x, x < n → coord m' x=(if S x then f x else coord m x) := by
  let m' : Fin n → Fin n := fun x => if hs : S x.val
    then ⟨f x.val,hS _ (fclosed _ hs)⟩ else m x
  have outside (x : ℕ) (hx : x < n) (hn : ¬S x) : ¬S (coord m x) := by
    intro hs
    have hh := closed _ hs
    rw [coord_invol hm x hx] at hh
    exact hn hh
  refine ⟨m',⟨?_,?_⟩,?_⟩
  · intro v hd
    have he : v=q := (Option.some.inj hd).symm
    subst v
    simpa [m',hq] using hm.1 q rfl
  · intro v hd
    by_cases hs:S v.val
    · have hs' := fclosed v.val hs
      have hneq : f v.val≠q.val := by
        intro hh
        exact hq (hh ▸ hs')
      obtain ⟨_,_,hadj⟩ := fedge v.val hs
      refine ⟨?_,?_,?_⟩
      · intro he
        apply hneq
        simpa [m',hs] using congrArg Fin.val (Option.some.inj he).symm
      · apply Fin.ext
        simpa [m',hs,hs',finvol _ hs]
      · simpa [m',hs] using hadj
    · have hs' : ¬S (m v).val := by
        simpa [coord_fin] using outside v.val v.isLt hs
      simpa [m',hs,hs'] using hm.2 v hd
  · intro x hx
    by_cases hs:S x <;> simp [m',coord,hx,hs]

def pathColor (a : ℕ) : I := if a%2=0 then 1 else 2

/-- Index origin chosen so consecutive path edges at even positions
have color 1 (second chosen matching), odd positions color 2.
No assertion from a graph merely having degree ≤2 suffices for this;
the separate spanning-order existence argument is necessary. -/
def Along {n : ℕ} (ms : I→Fin n→Fin n) : Prop :=
  ∀ a : ℕ, a+1 < n → coord (ms (pathColor a)) a = a+1

theorem along_edge {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hpath : Along ms) (a : ℕ) (ha : a+1 < n) : AdjN g a (a+1) := by
  let v : Fin n := ⟨a,by omega⟩
  let c := pathColor a
  have han : a<n := by omega
  have hm' : (ms c v).val=a+1 := by simpa [v,c,coord,han] using hpath a ha
  have hd : some (q c)≠some v := by
    intro he
    have eq := (hm c).1 v he
    have eq' := congrArg Fin.val eq
    change (ms c v).val=a at eq'
    omega
  have hadj := ((hm c).2 v hd).2.2
  have hv : ms c v=⟨a+1,ha⟩ := Fin.ext hm'
  exact ⟨v.isLt,ha,by simpa [hv] using hadj⟩

theorem adjN_symm {n : ℕ} {g : Graph n} {a b : ℕ} (h : AdjN g a b) :
    AdjN g b a := by
  obtain ⟨ha,hb,he⟩ := h
  exact ⟨hb,ha,adj_symm he⟩

theorem pathColor_congr {a b : ℕ} (h : a%2=b%2) :
    pathColor a=pathColor b := by simp [pathColor,h]

def Interval (a b x : ℕ) : Prop := a ≤ x ∧ x ≤ b

/-- Odd-length interval endpoints are fully covered by one path
matching. One can check the mate coordinate via the forward edge at x
or the reverse of the edge at x-1. -/
theorem interval_old {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hpath : Along ms) {a b x : ℕ} (hab : a < b)
    (hb : b < n) (hpar : a%2≠b%2) (hx : Interval a b x) :
    coord (ms (pathColor a)) x =
       if x%2=a%2 then x+1 else x-1 := by
  by_cases hp : x%2=a%2
  · have hxn : x+1 < n := by unfold Interval at hx; omega
    rw [if_pos hp,←pathColor_congr hp]
    exact hpath x hxn
  · have hprev : x-1+1=x := by unfold Interval at hx; omega
    have hxn : x-1+1 < n := by unfold Interval at hx; omega
    have hpar' : (x-1)%2=a%2 := by omega
    have h := hpath (x-1) hxn
    rw [pathColor_congr hpar',hprev] at h
    have hi := coord_invol (hm (pathColor a)) (x-1) (by omega)
    rw [h] at hi
    simpa [hp] using hi

theorem interval_inside_old {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hpath : Along ms) {a b x : ℕ} (hab : a < b)
    (hb : b < n) (hpar : a%2≠b%2) (hx : Interval a b x) :
    Interval a b (coord (ms (pathColor a)) x) ∧
    coord (ms (pathColor a)) x≠x := by
  rw [interval_old hm hpath hab hb hpar hx]
  unfold Interval at *
  split <;> omega

/-- Pair the strict interior after removing the two endpoints from a
path interval. The staggered adjacent pairs have the opposite color
to the original interval matching. -/
def innerMate (a x : ℕ) : ℕ :=
  if x%2=a%2 then x-1 else x+1

theorem innerMate_laws {a b x : ℕ} (hab : a < b) (hp : a%2≠b%2)
    (hx1 : a < x) (hx2 : x < b) :
    a < innerMate a x ∧ innerMate a x < b ∧
      innerMate a (innerMate a x)=x ∧
      (innerMate a x+1=x ∨ x+1=innerMate a x) := by
  unfold innerMate
  by_cases hh : x%2=a%2
  · rw [if_pos hh]
    have hh' : (x-1)%2≠a%2 := by omega
    rw [if_neg hh']
    omega
  · rw [if_neg hh]
    have hh' : (x+1)%2=a%2 := by omega
    rw [if_pos hh']
    omega

theorem innerMate_edge {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hpath : Along ms) {a b x : ℕ} (hab : a < b) (hb:b < n)
    (hp:a%2≠b%2) (hx1:a < x) (hx2:x < b) :
    AdjN g x (innerMate a x) := by
  obtain ⟨_,hi,_,he⟩ := innerMate_laws hab hp hx1 hx2
  rcases he with he | he
  · have hed := along_edge hm hpath (innerMate a x) (by omega)
    rw [he] at hed
    exact adjN_symm hed
  · have hed := along_edge hm hpath x (by omega)
    rwa [he] at hed

def flipOne (a b x : ℕ) : ℕ :=
  if x=a then b else if x=b then a else innerMate a x

/-- If an edge spans opposite parities and has length >1, replacing
the old path interval pairs by that edge and the staggered interior
gives another perfect matching after the SAME deletion. No omitted
vertex lies in this interval (proved from old coverage). -/
theorem forbid_opposite_chord {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (unique : ∀ i m, Matching g (some (q i)) m → m=ms i)
    (hpath : Along ms) {a b : ℕ} (hab:a+1 < b) (hb:b < n)
    (hp:a%2≠b%2) (hedge:AdjN g a b) : False := by
  let i := pathColor a
  let S := Interval a b
  have hS (x) (hx:S x) : x < n := by unfold S Interval at hx; omega
  have hq : ¬S (q i).val := by
    intro hbad
    have hfix := (coord_fixed (hm i) (q i).val (q i).isLt).mpr rfl
    have hne := (interval_inside_old hm hpath (by omega) hb hp hbad).2
    exact hne hfix
  have hclosed (x) (hx:S x) : S (coord (ms i) x) :=
    (interval_inside_old hm hpath (by omega) hb hp hx).1
  have hnew (x) (hx:S x) :
      S (flipOne a b x) ∧ flipOne a b (flipOne a b x)=x ∧
        AdjN g x (flipOne a b x) := by
    by_cases ha : x=a
    · subst x
      simp [S,Interval,flipOne,show b≠a by omega,show a ≤ b by omega,hedge]
    by_cases hb' : x=b
    · subst x
      simp [S,Interval,flipOne,show b≠a by omega,show a ≤ b by omega,adjN_symm hedge]
    have hx1:a < x := by unfold S Interval at hx; omega
    have hx2:x < b := by unfold S Interval at hx; omega
    obtain ⟨hn1,hn2,hinv,_⟩ := innerMate_laws (show a < b by omega) hp hx1 hx2
    have hn1' : innerMate a x≠a := by omega
    have hn2' : innerMate a x≠b := by omega
    simp [S,Interval,flipOne,ha,hb',hn1',hn2',hinv,
      show a ≤ innerMate a x by omega,show innerMate a x ≤ b by omega,
      innerMate_edge hm hpath (show a < b by omega) hb hp hx1 hx2]
  obtain ⟨m',hm',hpatch⟩ := coord_patch (hm i) S (flipOne a b)
      hS hq hclosed (fun x hx=>(hnew x hx).1)
      (fun x hx=>(hnew x hx).2.1) (fun x hx=>(hnew x hx).2.2)
  have he := unique i m' hm'
  have hp' := hpatch a (by omega)
  rw [he,if_pos (show S a from ⟨le_rfl,by omega⟩)] at hp'
  have hold := hpath a (by omega)
  change coord (ms i) a=a+1 at hold
  simp [flipOne] at hp'
  omega

/-- A crossing pair has disjoint odd-length side intervals. Their
middle edges are staggered independently and endpoints paired by the
two chords. -/
def flipCross (a b c d x : ℕ) : ℕ :=
  if x=a then c else if x=c then a else
  if x=b then d else if x=d then b else
  if x < b then innerMate a x else innerMate c x

theorem forbid_crossing {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (unique : ∀ i m, Matching g (some (q i)) m → m=ms i)
    (hpath : Along ms) {a b c d : ℕ}
    (hab:a < b) (hbc:b < c) (hcd:c < d) (hd:d < n)
    (hp1:a%2=c%2) (hp2:b%2=d%2) (hop:a%2≠b%2)
    (e1:AdjN g a c) (e2:AdjN g b d) : False := by
  let i := pathColor a
  let S := fun x => Interval a b x ∨ Interval c d x
  have hpc : pathColor c=i := pathColor_congr hp1.symm
  have hcdpar : c%2≠d%2 := by omega
  have hS (x) (hx:S x) : x < n := by rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
  have oldBoth (x) (hx:S x) : S (coord (ms i) x) ∧ coord (ms i) x≠x := by
    rcases hx with hleft|hright
    · obtain ⟨hcl,hne⟩ := interval_inside_old hm hpath hab (show b < n by omega) hop hleft
      exact ⟨Or.inl hcl,hne⟩
    · obtain ⟨hcl,hne⟩ := interval_inside_old hm hpath hcd hd hcdpar hright
      rw [hpc] at hcl hne
      exact ⟨Or.inr hcl,hne⟩
  have hq : ¬S (q i).val := by
    intro h
    exact (oldBoth _ h).2 ((coord_fixed (hm i) _ (q i).isLt).mpr rfl)
  have hnew (x) (hx:S x) :
      S (flipCross a b c d x) ∧ flipCross a b c d (flipCross a b c d x)=x ∧
        AdjN g x (flipCross a b c d x) := by
    have neac : a≠c := by omega
    have neab : a≠b := by omega
    have nead : a≠d := by omega
    have nebc : b≠c := by omega
    have nebd : b≠d := by omega
    have necd : c≠d := by omega
    by_cases ha:x=a
    · subst x
      simp [S,Interval,flipCross,neac,neac.symm,neab,nead,nebc,nebd,necd,
        show a ≤ b by omega,show c ≤ d by omega,e1]
    by_cases hb:x=b
    · subst x
      simp [S,Interval,flipCross,neac,neac.symm,neab,neab.symm,nead,nead.symm,
        nebc,nebc.symm,nebd,nebd.symm,necd,necd.symm,
        show a ≤ b by omega,show c ≤ d by omega,e2]
    by_cases hc:x=c
    · subst x
      simp [S,Interval,flipCross,neac,neac.symm,show a ≤ b by omega,adjN_symm e1]
    by_cases hd':x=d
    · subst x
      simp [S,Interval,flipCross,neac,neac.symm,neab,neab.symm,nead,nead.symm,
        nebc,nebc.symm,nebd,nebd.symm,necd,necd.symm,
        show a ≤ b by omega,adjN_symm e2]
    rcases hx with hx|hx
    · obtain ⟨hxa,hxb⟩ := hx
      have hx1:a < x := by omega
      have hx2:x < b := by omega
      obtain ⟨hn1,hn2,hinv,_⟩ := innerMate_laws hab hop hx1 hx2
      have hnA : innerMate a x≠a := by omega
      have hnB : innerMate a x≠b := by omega
      have hnC : innerMate a x≠c := by omega
      have hnD : innerMate a x≠d := by omega
      simp [S,Interval,flipCross,ha,hb,hc,hd',hx2,hnA,hnB,hnC,hnD,hn2,hinv,
        show a ≤ innerMate a x by omega,show innerMate a x ≤ b by omega,
        innerMate_edge hm hpath hab (show b < n by omega) hop hx1 hx2]
    · obtain ⟨hxc,hxd⟩ := hx
      have hx1:c < x := by omega
      have hx2:x < d := by omega
      have hx3:¬x < b := by omega
      obtain ⟨hn1,hn2,hinv,_⟩ := innerMate_laws hcd hcdpar hx1 hx2
      have hnA : innerMate c x≠a := by omega
      have hnB : innerMate c x≠b := by omega
      have hnC : innerMate c x≠c := by omega
      have hnD : innerMate c x≠d := by omega
      have hnE : ¬innerMate c x < b := by omega
      simp [S,Interval,flipCross,ha,hb,hc,hd',hx3,hnA,hnB,hnC,hnD,hnE,hinv,
        show c ≤ innerMate c x by omega,show innerMate c x ≤ d by omega,
        innerMate_edge hm hpath hcd hd hcdpar hx1 hx2]
  obtain ⟨m',hm',hpatch⟩ := coord_patch (hm i) S (flipCross a b c d)
      hS hq (fun x hx=>(oldBoth x hx).1) (fun x hx=>(hnew x hx).1)
      (fun x hx=>(hnew x hx).2.1) (fun x hx=>(hnew x hx).2.2)
  have he := unique i m' hm'
  have hp' := hpatch a (by omega)
  rw [he,if_pos (show S a from Or.inl ⟨le_rfl,by omega⟩)] at hp'
  have hold := hpath a (by omega)
  change coord (ms i) a=a+1 at hold
  simp [flipCross] at hp'
  omega

def fourMate (a c x : ℕ) : ℕ :=
  if x=a then a+1 else if x=a+1 then a else
  if x=c then c+1 else c

/-- If two nested chords' endpoints are adjacent on both sides, the
four vertices form a 1-alternating 4-cycle.  Swap the two chords for
the two path edges in the actual first matching.  All four vertices
are originally matched, so none is the omitted vertex. -/
theorem forbid_nested_four {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (unique : ∀ i m, Matching g (some (q i)) m → m=ms i)
    (hpath : Along ms) {a c : ℕ} (hac:a+1 < c) (hc:c+1 < n)
    (h1:coord (ms 0) a=c+1) (h2:coord (ms 0) (a+1)=c) : False := by
  let p := coord (ms 0)
  have h3 : p (c+1)=a := by
    have hh := coord_invol (hm 0) a (by omega)
    rw [h1] at hh
    exact hh
  have h4 : p c=a+1 := by
    have hh := coord_invol (hm 0) (a+1) (by omega)
    rw [h2] at hh
    exact hh
  let S := fun x => x=a ∨ x=a+1 ∨ x=c ∨ x=c+1
  have hS (x) (hx:S x) : x < n := by rcases hx with rfl|rfl|rfl|rfl <;> omega
  have hclosed (x) (hx:S x) : S (p x) ∧ p x≠x := by
    rcases hx with he|he|he|he <;> rw [he]
    · change S (coord (ms 0) a) ∧ coord (ms 0) a≠a
      rw [h1]; exact ⟨Or.inr (Or.inr (Or.inr rfl)),by omega⟩
    · change S (coord (ms 0) (a+1)) ∧ coord (ms 0) (a+1)≠a+1
      rw [h2]; exact ⟨Or.inr (Or.inr (Or.inl rfl)),by omega⟩
    · rw [h4]; exact ⟨Or.inr (Or.inl rfl),by omega⟩
    · rw [h3]; exact ⟨Or.inl rfl,by omega⟩
  have hq : ¬S (q 0).val := by
    intro ht
    exact (hclosed _ ht).2 ((coord_fixed (hm 0) _ (q 0).isLt).mpr rfl)
  have e1 := along_edge hm hpath a (by omega)
  have e2 := along_edge hm hpath c hc
  have hnew (x) (hx:S x) : S (fourMate a c x) ∧
      fourMate a c (fourMate a c x)=x ∧ AdjN g x (fourMate a c x) := by
    rcases hx with he|he|he|he <;> rw [he]
    all_goals simp [S,fourMate,show a+1≠a by omega,show c≠a by omega,
      show c≠a+1 by omega,show c+1≠a by omega,show c+1≠a+1 by omega,
      show c+1≠c by omega,e1,e2,adjN_symm e1,adjN_symm e2]
  obtain ⟨m',hm',hpatch⟩ := coord_patch (hm 0) S (fourMate a c)
    hS hq (fun x hx=>(hclosed x hx).1) (fun x hx=>(hnew x hx).1)
    (fun x hx=>(hnew x hx).2.1) (fun x hx=>(hnew x hx).2.2)
  have he := unique 0 m' hm'
  have hp' := hpatch a (by omega)
  rw [he,if_pos (show S a from Or.inl rfl),h1] at hp'
  simp [fourMate] at hp'
  omega

/-- All arithmetic assumptions now follow from graph-native matching
uniqueness and an actual alternating spanning order.  The separate
order-existence bridge is the ONLY extra structural assumption of
this theorem. -/
theorem ordered_single_color_core_small {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hmin : Minimal g (marks q))
    (hm : ∀ i,Matching g (some (q i)) (ms i)) (hs : SingleColor g ms)
    (hpath : Along ms) : n=1 ∨ n=3 := by
  have uniq (i) (m) (h:Matching g (some (q i)) m) : m=ms i :=
    core_matching_unique hmin hm hs i h
  let p := coord (ms 0)
  have usedEdge (a b : ℕ) (ha:a < n) (hb:b < n) (hab:a < b) (he:p a=b) :
      AdjN g a b := by
    let v : Fin n := ⟨a,ha⟩
    have hv : ms 0 v=⟨b,hb⟩ := Fin.ext (by simpa [p,coord,v,ha] using he)
    have hd : some (q 0)≠some v := by
      intro hd
      have hh := (hm 0).1 v hd
      rw [hv] at hh
      have hval := congrArg Fin.val hh
      change b=a at hval
      omega
    exact ⟨ha,hb,by simpa [hv] using ((hm 0).2 v hd).2.2⟩
  have hpar (a b : ℕ) (hab:a < b) (hb:b < n) (he:p a=b) : a%2=b%2 := by
    by_contra hne
    by_cases hadj : b=a+1
    · have hbn : a+1<n := by omega
      have han : a<n := by omega
      have he' : p a=a+1 := he.trans hadj
      have hpathpair := hpath a hbn
      let v : Fin n := ⟨a,han⟩
      let w : Fin n := ⟨a+1,hbn⟩
      have h01 : ms 0 v=w := Fin.ext (by simpa [p,coord,v,w,han] using he')
      have h02 : ms (pathColor a) v=w := Fin.ext (by simpa [coord,v,w,han] using hpathpair)
      obtain ⟨_,_,e⟩ := usedEdge a (a+1) han hbn (by omega) he'
      have hc := hs v w e 0 (pathColor a) h01 h02
      unfold pathColor at hc
      split at hc <;> norm_num at hc
    · exact forbid_opposite_chord hm uniq hpath (by omega) hb hne
        (usedEdge a b (by omega) hb hab he)
  have h : ChordOrder n (q 0).val p := by
    refine ⟨(q 0).isLt,?_,coord_invol (hm 0),coord_fixed (hm 0),hpar,?_,?_⟩
    · intro x hx; exact coord_bounded hx
    · intro a b c d hab hbc hcd hd h1 h2
      by_contra he
      exact forbid_crossing hm uniq hpath hab hbc hcd hd
        (hpar a c (by omega) (by omega) h1)
        (hpar b d (by omega) hd h2) he
        (usedEdge a c (by omega) (by omega) (by omega) h1)
        (usedEdge b d (by omega) hd (by omega) h2)
    · intro a c ha hc h1 h2
      exact forbid_nested_four hm uniq hpath ha hc h1 h2
  exact h.order_eq_one_or_three

#print axioms coord_patch
#print axioms forbid_opposite_chord
#print axioms forbid_crossing
#print axioms forbid_nested_four
#print axioms ordered_single_color_core_small

end
end LovaszMin.BasisCatalog
