import LovaszFourSevenSelection
import Mathlib.Data.List.Nodup

/- Exact coordinate symmetry of three pairs. These are ordinary
finite bijections of seven labels, not an enumeration of graphs.
No permutation table is needed. -/
namespace LovaszMin.FourSevenCoordinates
open FourSevenFlip FourSevenPaths FourSevenSelection
open Classical
noncomputable section

def labels (r a b c : W) (m : W→W) : List W := [a,m a,b,m b,c,m c,r]
def coord (r a b c : W) (m : W→W) (x : W) : W :=
  (labels r a b c m).get ⟨x.val,by simpa [labels] using x.isLt⟩

def Separated (r a b c : W) (m : W→W) : Prop :=
  a≠r ∧ b≠r ∧ c≠r ∧ a≠b ∧ a≠m b ∧ a≠c ∧ a≠m c ∧ b≠c ∧ b≠m c

theorem coords_nodup {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m) (h : Separated r a b c m) :
    (labels r a b c m).Nodup := by
  rcases h with ⟨ha,hb,hc,hab,hab',hac,hac',hbc,hbc'⟩
  have hi := BasisCatalog.mate_involution hm
  have hR := hm.1 r rfl
  have inj := Function.Involutive.injective hi
  have ha' := (matching_noFixed hm (fun e=>ha (Option.some.inj e).symm)).symm
  have hb' := (matching_noFixed hm (fun e=>hb (Option.some.inj e).symm)).symm
  have hc' := (matching_noFixed hm (fun e=>hc (Option.some.inj e).symm)).symm
  have mar : m a≠r := by intro e; apply ha; apply inj; rwa [hR]
  have mbr : m b≠r := by intro e; apply hb; apply inj; rwa [hR]
  have mcr : m c≠r := by intro e; apply hc; apply inj; rwa [hR]
  have mab : m a≠b := fun e=>hab' (by simpa only [hi] using congrArg m e)
  have mac : m a≠c := fun e=>hac' (by simpa only [hi] using congrArg m e)
  have mbc : m b≠c := fun e=>hbc' (by simpa only [hi] using congrArg m e)
  have mamb : m a≠m b := fun e=>hab (inj e)
  have mamc : m a≠m c := fun e=>hac (inj e)
  have mbmc : m b≠m c := fun e=>hbc (inj e)
  simp [labels,ha,hb,hc,hab,hab',hac,hac',hbc,hbc',ha',hb',hc',
    mar,mbr,mcr,mab,mac,mbc,mamb,mamc,mbmc]

theorem coord_injective {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m) (h : Separated r a b c m) :
    Function.Injective (coord r a b c m) := by
  intro u v he
  have hh := (coords_nodup hm h).get_inj_iff.mp he
  exact Fin.ext (congrArg (fun x : Fin (labels r a b c m).length => x.val) hh)

def labeling {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m) (h : Separated r a b c m) : W≃W :=
  Equiv.ofBijective _ ⟨coord_injective hm h,Finite.surjective_of_injective (coord_injective hm h)⟩

theorem labeling_root {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m) (h : Separated r a b c m) :
    labeling hm h root=r := by rfl

theorem labeling_commutes {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m) (h : Separated r a b c m) :
    ∀ v, m (labeling hm h v)=labeling hm h (baseMate v) := by
  have hi := BasisCatalog.mate_involution hm
  have hr := hm.1 r rfl
  apply fin7Cases
  · rfl
  · exact hi a
  · rfl
  · exact hi b
  · rfl
  · exact hi c
  · exact hr

/-- If a,b are paired, choose the third pair from a vertex outside
the already occupied root and two pairs. Five listed labels cannot
exhaust seven. -/
theorem paired_labeling {g : Graph 7} {r a b c : W} {m : W→W}
    (hm : Matching g (some r) m)
    (ha : a≠r) (hc : c≠r) (hp : m a=b)
    (hac : a≠c) (hbc : b≠c) :
    ∃ e : W≃W, e root=r ∧ (∀ v,m (e v)=e (baseMate v)) ∧
      e 0=a ∧ e 1=b ∧ e 2=c := by
  classical
  have hi := BasisCatalog.mate_involution hm
  let S : Finset W := {r,a,b,c,m c}
  have hs : ∃ d : W,d∉S := by
    by_contra hn
    push_neg at hn
    have he : S=Finset.univ := Finset.eq_univ_of_forall hn
    have hcard : S.card≤5 := Finset.card_le_five
    rw [he] at hcard
    simp at hcard
  obtain ⟨d,hd⟩ := hs
  have hds : d≠r ∧ d≠a ∧ d≠b ∧ d≠c ∧ d≠m c := by
    simpa [S] using hd
  rcases hds with ⟨hdr,hda,hdb,hdc,hdmc⟩
  have hac' : a≠m c := by
    intro he
    have h := congrArg m he
    rw [hp,hi] at h
    exact hbc h
  have had' : a≠m d := by
    intro he
    have h := congrArg m he
    rw [hp,hi] at h
    exact hdb h.symm
  have hcd' : c≠m d := by
    intro he
    have h := congrArg m he
    rw [hi] at h
    exact hdmc h.symm
  have sep : Separated r a c d m :=
    ⟨ha,hc,hdr,hac,hac',hda.symm,had',hdc.symm,hcd'⟩
  refine ⟨labeling hm sep,labeling_root hm sep,labeling_commutes hm sep,rfl,?_,rfl⟩
  exact hp

/-- Exactly two seed patterns occur up to a permutation of the three
nonbase tests and a relabeling of three M0 pairs: 111 or 210. -/
theorem seed_normalization {g : Graph 7} {r : W} {m : W→W}
    (hm : Matching g (some r) m)
    (A : Fin 3→W) (ha : Function.Injective A) (hnr : ∀ i,A i≠r) :
    ∃ (s : Bool) (p : Equiv.Perm (Fin 3)) (e : W≃W),
      e root=r ∧ (∀ v,m (e v)=e (baseMate v)) ∧
      ∀ i,e (emb (seed s i))=A (p i) := by
  have hi := BasisCatalog.mate_involution hm
  have ne01 : A 0≠A 1 := fun h=>by have hh := ha h; contradiction
  have ne02 : A 0≠A 2 := fun h=>by have hh := ha h; contradiction
  have ne12 : A 1≠A 2 := fun h=>by have hh := ha h; contradiction
  by_cases h01 : A 0=m (A 1)
  · have hp : m (A 0)=A 1 := by rw [h01,hi]
    obtain ⟨e,hr,hcomm,h0,h1,h2⟩ :=
      paired_labeling hm (hnr 0) (hnr 2) hp ne02 ne12
    refine ⟨true,Equiv.refl _,e,hr,hcomm,?_⟩
    exact fin3Cases _ h0 h1 h2
  by_cases h02 : A 0=m (A 2)
  · have hp : m (A 0)=A 2 := by rw [h02,hi]
    obtain ⟨e,hr,hcomm,h0,h1,h2⟩ :=
      paired_labeling hm (hnr 0) (hnr 1) hp ne01 ne12.symm
    refine ⟨true,Equiv.swap 1 2,e,hr,hcomm,?_⟩
    apply fin3Cases
    · exact h0
    · simpa [seed,emb] using h1
    · simpa [seed,emb] using h2
  by_cases h12 : A 1=m (A 2)
  · obtain ⟨e,hr,hcomm,h0,h1,h2⟩ :=
      paired_labeling hm (hnr 2) (hnr 0) h12.symm ne02.symm ne01.symm
    refine ⟨true,Equiv.swap 0 2,e,hr,hcomm,?_⟩
    apply fin3Cases
    · simpa [seed,emb] using h0
    · exact h1
    · simpa [seed,emb] using h2
  have sep : Separated r (A 0) (A 1) (A 2) m :=
    ⟨hnr 0,hnr 1,hnr 2,ne01,h01,ne02,h02,ne12,h12⟩
  refine ⟨false,Equiv.refl _,labeling hm sep,labeling_root hm sep,labeling_commutes hm sep,?_⟩
  exact fin3Cases _ rfl rfl rfl

#print axioms coords_nodup
#print axioms coord_injective
#print axioms labeling_commutes
#print axioms paired_labeling
#print axioms seed_normalization
end
end LovaszMin.FourSevenCoordinates

