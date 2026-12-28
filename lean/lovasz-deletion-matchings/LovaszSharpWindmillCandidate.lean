import LovaszThirteenDistinctCandidate
namespace LovaszMin.SharpWindmillCandidate
open FourSmallGeneral FourGenericHierarchy ThirteenDistinctCandidate
def ord (k : Fin 5) : Nat := 5+2*k.val
abbrev W (k : Fin 5) := Fin (ord k)
def lab (k : Fin 5) (x : Nat) : W k :=
  ⟨x % ord k,Nat.mod_lt _ (by unfold ord;omega)⟩
def edgesNat (k : Fin 5) : List (Nat×Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)] ++
  (List.range k.val).flatMap (fun j=>[(1+j,5+2*j),(5+2*j,6+2*j)])
def raw (k : Fin 5) (u v : W k) : Bool :=
  (edgesNat k).contains (u.val,v.val)
def graph (k : Fin 5) : Graph (ord k) where
  adj u v := raw k u v || raw k v u
  symm u v := Bool.or_comm _ _
  loopless := by
    have h : ∀ j : Fin 5,∀ u : W j,(raw j u u||raw j u u)=false := by decide +kernel
    exact h k
def rootAt (k : Fin 5) (i : Fin 4) : W k :=
  lab k (if i.val<k.val then 6+2*i.val else 1+i.val)
def marks (k : Fin 5) (i : Fin 4) : Option (W k) := some (rootAt k i)
def peelNat (k : Fin 5) (i : Fin 4) : List (Nat×Nat) :=
  (List.range k.val).map (fun j=>if j=i.val then (5+2*j,1+j) else (6+2*j,5+2*j)) ++
  [(if i.val%2=0 then i.val+2 else i.val,0),
    (if i.val<2 then 3 else 1,if i.val<2 then 4 else 2)]
def pairs (k : Fin 5) (i : Fin 4) : List (W k×W k) :=
  (peelNat k i).map (fun (a,b)=>(lab k a,lab k b))
def mate (k : Fin 5) (i : Fin 4) (v : W k) : W k :=
  match (pairs k i).find? (fun e=>e.1==v||e.2==v) with
  | none=>v | some e=>if e.1=v then e.2 else e.1
def cover (k : Fin 5) (i : Fin 4) : Bool :=
  (List.finRange (ord k)).all (fun v=>v==rootAt k i || (pairs k i).any (fun e=>v==e.1||v==e.2))

theorem peels_ok : ∀ k i,peelCheck (graph k) [rootAt k i] (pairs k i)=true := by decide +kernel
theorem mates_ok : ∀ k i,matchingB (graph k) (marks k i) (mate k i)=true := by decide +kernel
theorem cover_ok : ∀ k i,cover k i=true := by decide +kernel
theorem edge_cover : ∀ (k : Fin 5)(a b : W k),(graph k).adj a b=true→
    ∃ i:Fin 4,marks k i≠some a∧marks k i≠some b∧(mate k i a=b∨mate k i b=a) := by decide +kernel
theorem high_exact : ∀ k : Fin 5,(High (graph k)).card=k.val+1 := by decide +kernel
theorem triangles_ok : ∀ k : Fin 5,
  (graph k).adj (lab k 0) (lab k 1)=true∧(graph k).adj (lab k 1) (lab k 2)=true∧
  (graph k).adj (lab k 2) (lab k 0)=true := by decide +kernel

theorem matching (k:Fin 5)(i:Fin 4):Matching (graph k) (marks k i) (mate k i) :=
  (matchingB_iff _ _ _).mp (mates_ok k i)
theorem force_pairs (k:Fin 5)(i:Fin 4)(m:W k→W k)(hm:Matching (graph k) (marks k i) m):
    ∀ e∈pairs k i,m e.1=e.2∧m e.2=e.1 := by
  have hr:m (rootAt k i)=rootAt k i:=hm.1 _ rfl
  apply peel_forces hm [rootAt k i] (pairs k i) (by simp) ?_ (peels_ok k i)
  intro v hv
  have he:v=rootAt k i:=by simpa using hv
  simp [he,hr]
theorem unique_mate (k:Fin 5)(i:Fin 4)(m:W k→W k)(hm:Matching (graph k) (marks k i) m):
    m=mate k i := by
  funext v
  have hc:=cover_ok k i
  unfold cover at hc
  have h:=List.all_eq_true.mp hc v (by simp)
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with hv|hv
  · exact (hm.1 v (by simp [marks,hv])).trans ((matching k i).1 v (by simp [marks,hv])).symm
  · obtain ⟨e,he,hp⟩:=List.any_eq_true.mp hv
    have h1:=force_pairs k i m hm e he
    have h2:=force_pairs k i (mate k i) (matching k i) e he
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp with hv|hv
    · simpa [hv] using h1.1.trans h2.1.symm
    · simpa [hv] using h1.2.trans h2.2.symm

theorem admissible (k:Fin 5):AdmissibleT (graph k) (marks k) :=
  fun i=>⟨mate k i,matching k i⟩
theorem minimal (k:Fin 5):MinimalT (graph k) (marks k) := by
  intro a b hab
  obtain ⟨i,ha,hb,hm⟩:=edge_cover k a b hab
  exact ⟨i,forced_remove ha hb (fun m h=>by rw [unique_mate k i m h];exact hm)⟩
theorem nonbip (k:Fin 5):¬Bipartite (graph k) := by
  rintro ⟨c,h⟩
  have ht:=triangles_ok k
  have h1:=h _ _ ht.1
  have h2:=h _ _ ht.2.1
  have h3:=h _ _ ht.2.2
  cases h0:c (lab k 0) <;> cases h1c:c (lab k 1) <;> cases h2c:c (lab k 2) <;> simp_all
theorem labeled_upper (k:Fin 5)(hk:k.val≤3)(g:Graph (ord k))(ds:Fin 4→Option (W k))
    (ha:AdmissibleT g ds)(hm:MinimalT g ds):(High g).card≤k.val+1 := by
  fin_cases k
  · exact FiveAllRootBound.five_any_tests_high_at_most_one g ds ha hm
  · exact SevenResidual.seven_high_at_most_two g ds ha hm
  · exact SevenResidual.nine_high_at_most_three g ds ha hm
  · exact ElevenFinal.eleven_high_at_most_four g ds ha hm
  · change 4 ≤ 3 at hk
    omega

noncomputable section
open Classical
def Conditions {n:Nat}(G:SimpleGraph (Fin n))(Z:Fin 4→Finset (Fin n)) : Prop :=
  (∀ i,(Z i).card≤1) ∧
  (∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set (Fin n))ᶜ∧M.IsMatching) ∧
  (∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set (Fin n))ᶜ∧M.IsMatching)
def highNative {n:Nat}(G:SimpleGraph (Fin n)):Nat:=
  (Finset.univ.filter (fun v=>3≤G.degree v)).card
def HighValues (n:Nat)(nonbipOnly:Bool):Set Nat :=
  {h | ∃ (G:SimpleGraph (Fin n))(Z:Fin 4→Finset (Fin n)),
       Conditions G Z ∧ (nonbipOnly=true→¬NativeBipartite G) ∧ h=highNative G}

theorem exact_native_witness (k:Fin 5)(b:Bool):k.val+1∈HighValues (ord k) b := by
  let e:=Equiv.refl (W k)
  let G:=decode (graph k)
  let Z:Fin 4→Finset (W k):=fun i=>{rootAt k i}
  have hZ (i:Fin 4)(v:W k):v∈Z i↔marks k i=some (e v):=by simp [Z,marks,e,eq_comm]
  have he:encode e G=graph k:=encode_decode _
  refine ⟨G,Z,⟨fun i=>by simp [Z],?_,?_⟩,?_,?_⟩
  · intro i
    apply (nativePerfect_iff_subgraphMatching G (Z i)).mp
    apply (pairing_transport e G (Z i) (marks k i) (hZ i)).mpr
    rw [he];exact admissible k i
  · intro a b hab
    have ha:(graph k).adj a b=true:=by rw [←he];exact (encode_adj e G a b).mpr hab
    obtain ⟨i,hi⟩:=minimal k a b ha
    refine ⟨i,?_⟩
    intro hp
    apply hi
    have ht:=(pairing_transport e (nativeRemove G a b) (Z i) (marks k i) (hZ i)).mp ((nativePerfect_iff_subgraphMatching _ _).mpr hp)
    rw [encode_remove,he] at ht
    exact ht
  · intro _ hb
    exact nonbip k (by simpa [he] using (bipartite_transport e G).mp hb)
  · have hdeg (v:W k):G.degree v=degree (graph k) v:=by
      rw [←nativeDegree_eq_mathlib]
      have hh:=degree_transport e G v
      simpa [he,e] using hh.symm
    have hcard:highNative G=(High (graph k)).card:=by
      unfold highNative High
      congr 1
      ext v
      simp [hdeg]
    rw [hcard,high_exact]

theorem sharp_maximum (k:Fin 5)(hk:k.val≤3)(b:Bool):
    IsGreatest (HighValues (ord k) b) (k.val+1) := by
  refine ⟨exact_native_witness k b,?_⟩
  intro h hh
  obtain ⟨G,Z,⟨hZ,ha,hm⟩,_,rfl⟩:=hh
  exact native_bound_of_labeled (fun g ds ha hm=>labeled_upper k hk g ds ha hm)
    G Z (by simp) hZ ha hm
theorem max_five (b:Bool):IsGreatest (HighValues 5 b) 1 := sharp_maximum 0 (by decide) b
theorem max_seven (b:Bool):IsGreatest (HighValues 7 b) 2 := sharp_maximum 1 (by decide) b
theorem max_nine (b:Bool):IsGreatest (HighValues 9 b) 3 := sharp_maximum 2 (by decide) b
theorem max_eleven (b:Bool):IsGreatest (HighValues 11 b) 4 := sharp_maximum 3 (by decide) b
-- Only a lower witness, not a statement about maximum at order 13.
theorem f13_at_least_five (b:Bool):5∈HighValues 13 b := exact_native_witness 4 b

#print axioms unique_mate
#print axioms exact_native_witness
#print axioms sharp_maximum
#print axioms f13_at_least_five
end
end LovaszMin.SharpWindmillCandidate
