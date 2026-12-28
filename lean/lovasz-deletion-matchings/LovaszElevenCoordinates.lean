import LovaszElevenWalk
namespace LovaszMin.ElevenCoordinates
open Classical ElevenCount ElevenPair BasisCatalog FourSmallGeneral
noncomputable section
variable {q : Test→W} {g : Graph 11} {ms : Test→W→W}

def CoordShape (q : Test→W) (ms : Test→W→W) (i j : Test)
    (e : Equiv.Perm W) (L : Nat) : Prop :=
  (L=9∨L=11) ∧ e 0=q j ∧
  ∃ hL : L-1<11, e ⟨L-1,hL⟩=q i ∧
    (∀ k (hk:k+1<L) (hkn:k+1<11),
      ms (if k%2=0 then i else j) (e ⟨k,by omega⟩)=e ⟨k+1,hkn⟩) ∧
    (L=9→ms i (e 9)=e 10 ∧ ms j (e 9)=e 10)

theorem common_eq_edges (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hq : Function.Injective q) {i j : Test} (hij : i≠j) {v : W} :
    ms i v=ms j v → s(v,ms i v)∈selectedEdges (ms i)∩selectedEdges (ms j) := by
  intro he
  have hvi : v≠q i := by
    intro hv
    have hfix := (mate_fixed_iff (hm i) v).mpr hv
    have h := (mate_fixed_iff (hm j) v).mp (he.symm.trans hfix)
    exact hij (hq (hv.symm.trans h))
  have hvj : v≠q j := by
    intro hv
    have hfix := (mate_fixed_iff (hm j) v).mpr hv
    exact hvi ((mate_fixed_iff (hm i) v).mp (he.trans hfix))
  exact Finset.mem_inter.mpr ⟨selected_mem (hm i) hvi,by rw [he]; exact selected_mem (hm j) hvj⟩

theorem pair_coordinates (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hq : Function.Injective q) {i j : Test} (hij : i≠j)
    (hi : UniqueRoot g q ms i)
    (hsmall : (selectedEdges (ms i)∩selectedEdges (ms j)).card≤1) :
    ∃ e L, CoordShape q ms i j e L := by
  have ht : ∀ a b : Test,∃ t : Test,t≠a∧t≠b := by decide
  obtain ⟨c,hci,hcj⟩ := ht i j
  let triple : I→Test := fun k=>if k=1 then i else if k=2 then j else c
  have htr : Function.Injective triple := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [triple,hij,hij.symm,hci,hcj,hci.symm,hcj.symm]
  let r:=q∘triple
  let M:=ms∘triple
  have hmatch (k : I) : Matching g (some (r k)) (M k) := hm (triple k)
  have hr := hq.comp htr
  have hu : ∀ p,Matching g (some (r 1)) p→p=M 1 := by simpa [r,M,triple,UniqueRoot] using hi
  let C := selectedEdges (ms i)∩selectedEdges (ms j)
  by_cases hn:C=∅
  · have hd : ∀ v,v≠r 1→v≠r 2→M 2 v≠M 1 v := by
      intro v _ _ he
      have h := common_eq_edges hm hq hij (show ms i v=ms j v from by simpa [M,triple] using he.symm)
      change s(v,ms i v)∈C at h
      simp [hn] at h
    obtain ⟨e,h0,h1,hpath⟩ := pair_coordinate_exists hmatch hr hu hd
    refine ⟨e,11,Or.inr rfl,?_,by decide,?_,?_,by simp⟩
    · simpa [r,triple] using h0
    · simpa [r,triple] using h1
    · intro k hk hkn
      have h := hpath k hkn
      by_cases he:k%2=0 <;> simpa [pathColor,he,M,triple] using h
  have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨ed,hed⟩ := hne
  obtain ⟨a,b⟩ := ed
  have hab : a≠b := by
    intro h
    subst b
    have h' := (Finset.mem_inter.mp hed).1
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h'
    have hl := (Finset.mem_filter.mp hv).2
    rcases Sym2.eq_iff.mp he with h|h <;> simp_all
  have hma := selected_mate (hm i) hab (Finset.mem_inter.mp hed).1
  have hmb := selected_mate (hm j) hab (Finset.mem_inter.mp hed).2
  have hmai := mate_symm (hm i) hab hma
  have hmbi := mate_symm (hm j) hab hmb
  have hfixed (v : W) : ms i v=ms j v↔v=a∨v=b := by
    constructor
    · intro he
      have hv := common_eq_edges hm hq hij he
      have h := Finset.card_le_one.mp hsmall _ hv _ hed
      rcases Sym2.eq_iff.mp h with hh|hh
      · exact Or.inl hh.1
      · exact Or.inr hh.1
    · rintro (rfl|rfl)
      · exact hma.trans hmb.symm
      · exact hmai.trans hmbi.symm
  obtain ⟨w,hw,hsupport⟩ := pair_diff_path hmatch hr hu
  have hs (v : W) : (∃ k≤w.length,w.getVert k=v)↔v≠a∧v≠b := by
    rw [hsupport]
    change M 2 v≠M 1 v↔v≠a∧v≠b
    have hh : ms j v=ms i v↔v=a∨v=b := by rw [eq_comm, hfixed]
    simpa [M,triple,hh,not_or]
  let f : Fin (w.length+1)→W:=fun k=>w.getVert k.val
  have hf : Function.Injective f := by
    intro x y he
    exact Fin.ext (hw.getVert_injOn (by omega : x.val≤w.length) (by omega : y.val≤w.length) he)
  have hset : Finset.univ.image f = ((Finset.univ : Finset W).erase a).erase b := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,and_true,Finset.mem_erase]
    constructor
    · rintro ⟨k,hk⟩
      have h := (hs v).mp ⟨k.val,by omega,hk⟩
      exact ⟨h.2,h.1⟩
    · intro h
      obtain ⟨k,hk,he⟩ := (hs v).mpr ⟨h.2,h.1⟩
      exact ⟨⟨k,by omega⟩,he⟩
  have hcard := congrArg Finset.card hset
  rw [Finset.card_image_of_injective _ hf,Finset.card_erase_of_mem (by simp [hab.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ a)] at hcard
  simp at hcard
  have hlen : w.length=8 := by omega
  let F : W→W:=fun k=>if k.val<9 then w.getVert k.val else if k.val=9 then a else b
  have hF : Function.Injective F := by
    intro u v he
    by_cases hu:u.val<9 <;> by_cases hv:v.val<9
    · apply Fin.ext
      exact hw.getVert_injOn (by omega : u.val≤w.length) (by omega : v.val≤w.length) (by simpa [F,hu,hv] using he)
    · have h := (hs (w.getVert u.val)).mp ⟨u.val,by omega,rfl⟩
      by_cases ht:v.val=9 <;> simp [F,hu,hv,ht] at he <;> tauto
    · have h := (hs (w.getVert v.val)).mp ⟨v.val,by omega,rfl⟩
      by_cases ht:u.val=9 <;> simp [F,hu,hv,ht] at he <;> exact False.elim (by tauto)
    · by_cases ha:u.val=9 <;> by_cases hb:v.val=9 <;> simp [F,hu,hv,ha,hb] at he
      · exact Fin.ext (by omega)
      · contradiction
      · exact False.elim (hab he.symm)
      · exact Fin.ext (by omega)
  let e := Equiv.ofBijective F ⟨hF,Finite.injective_iff_surjective.mp hF⟩
  refine ⟨e,9,Or.inl rfl,?_,by decide,?_,?_,?_⟩
  · change F 0=q j
    simpa [F,r,triple] using w.getVert_zero
  · change F 8=q i
    simpa [F,r,triple,hlen] using w.getVert_length
  · intro k hk hkn
    have h := twoColor_path_alternates hmatch hw k (by omega)
    change ms (if k%2=0 then i else j) (F ⟨k,by omega⟩)=F ⟨k+1,hkn⟩
    have hk' : k<9 := by omega
    by_cases hz:k%2=0 <;> simpa [F,hk,hk',M,triple,pathColor,hz] using h
  · intro _
    change ms i (F 9)=F 10 ∧ ms j (F 9)=F 10
    simpa [F] using And.intro hma hmb

#print axioms common_eq_edges
#print axioms pair_coordinates
end
end LovaszMin.ElevenCoordinates
