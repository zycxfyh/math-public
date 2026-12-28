import LovaszElevenNormalized
namespace LovaszMin.ElevenMasks
open ElevenCount ElevenParity ElevenNormalized BasisCatalog
abbrev Edge:=W×W

def groupEdges (s p c:Bool) : List Edge := (List.finRange 11).flatMap (fun a=>
  ((List.finRange 11).filter (fun b=>decide (a<b) && (color s p a==c) && (color s p b==c) && !(baseB s a b))).map (fun b=>(a,b)))
def groupVertices (s p c:Bool) : List W := (List.finRange 11).filter (fun a=>color s p a==c)
def maskFor (f:Edge→Bool) : List Edge→Nat
  | []=>0
  | e::es=>(if f e then 1 else 0) ||| (maskFor f es <<< 1)
def readMask (m:Nat) (es:List Edge) : List Edge := (es.zipIdx.filter (fun x=>m.testBit x.2)).map Prod.fst

theorem maskFor_bit (f:Edge→Bool)(es:List Edge)(k:Nat) :
    (maskFor f es).testBit k=(es[k]?).elim false f := by
  induction es generalizing k with
  | nil => simp [maskFor]
  | cons e es ih =>
    cases k with
    | zero => cases h:f e <;> simp [maskFor,h]
    | succ k => cases h:f e <;> simp [maskFor,h,ih,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem maskFor_or (f h:Edge→Bool)(es:List Edge) : maskFor f es ||| maskFor h es=maskFor (fun e=>f e||h e) es := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or,maskFor_bit]
  cases es[k]? <;> rfl

theorem maskFor_congr {f h:Edge→Bool}{es:List Edge}(he:∀ e∈es,f e=h e) : maskFor f es=maskFor h es := by
  induction es with
  | nil=>rfl
  | cons x xs ih=>
    simp [maskFor,he x (by simp),ih (fun e he'=>he e (by simp [he']))]

theorem readMask_mem {m:Nat}{es:List Edge}{e:Edge} :
    e∈readMask m es ↔ ∃ k,es[k]?=some e∧m.testBit k=true := by
  simp only [readMask,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨x,k⟩,⟨h,hb⟩,he⟩
    change x=e at he
    subst x
    exact ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp h,hb⟩
  · rintro ⟨k,h,hb⟩
    exact ⟨(e,k),⟨List.mk_mem_zipIdx_iff_getElem?.mpr h,hb⟩,rfl⟩

theorem readMask_encode (f:Edge→Bool)(es:List Edge)(e:Edge) :
    e∈readMask (maskFor f es) es ↔ e∈es∧f e=true := by
  rw [readMask_mem]
  constructor
  · rintro ⟨k,h,hb⟩
    refine ⟨List.mem_iff_getElem?.mpr ⟨k,h⟩,?_⟩
    simpa [maskFor_bit,h] using hb
  · rintro ⟨he,hb⟩
    obtain ⟨k,h⟩:=List.mem_iff_getElem?.mp he
    exact ⟨k,h,by simp [maskFor_bit,h,hb]⟩

def disjointEdge (a b:Edge) : Bool := (a.1 != b.1)&&(a.1 != b.2)&&(a.2 != b.1)&&(a.2 != b.2)
def allPartial : List Edge→List (List Edge)
  | []=>[[]]
  | e::es=>let xs:=allPartial es; xs ++ ((xs.filter (fun l=>l.all (disjointEdge e))).map (fun l=>e::l))
def partialMasks (es:List Edge) : List Nat := (allPartial es).map (fun l=>maskFor (fun e=>l.contains e) es)

theorem allPartial_filter (f:Edge→Bool)(es:List Edge)(hn:es.Nodup)
    (hd:∀ a∈es,∀ b∈es,a≠b→f a=true→f b=true→disjointEdge a b=true) :
    es.filter f∈allPartial es := by
  induction es with
  | nil=>simp [allPartial]
  | cons e es ih=>
    have h:=ih (List.nodup_cons.mp hn).2 (fun a ha b hb hne ha' hb'=>hd a (by simp [ha]) b (by simp [hb]) hne ha' hb')
    by_cases he:f e=true
    · simp only [List.filter_cons,he,if_true,allPartial,List.mem_append,List.mem_map,List.mem_filter]
      apply Or.inr
      refine ⟨es.filter f,⟨h,?_⟩,rfl⟩
      rw [List.all_eq_true]
      intro b hb
      have hbf:=List.mem_filter.mp hb
      have hne:e≠b:=fun heq=>(List.nodup_cons.mp hn).1 (heq ▸ hbf.1)
      exact hd e (by simp) b (by simp [hbf.1]) hne he hbf.2
    · have hf:f e=false:=by simpa using he
      simp [hf,allPartial,h]

theorem partial_mask_mem (f:Edge→Bool)(es:List Edge)(hn:es.Nodup)
    (hd:∀ a∈es,∀ b∈es,a≠b→f a=true→f b=true→disjointEdge a b=true) :
    maskFor f es∈partialMasks es := by
  apply List.mem_map.mpr
  refine ⟨es.filter f,allPartial_filter f es hn hd,?_⟩
  apply maskFor_congr
  intro e he
  simp [List.contains_iff_mem,he]

theorem groups_order : ∀ s p c, (groupEdges s p c).Nodup ∧
    ∀ e ∈ groupEdges s p c,e.1<e.2 := by decide +kernel

theorem groups_exact : ∀ s p c (a b:W), a<b→
    ((a,b)∈groupEdges s p c ↔ color s p a=c∧color s p b=c∧baseB s a b=false) := by decide +kernel

noncomputable section
open Classical

theorem matched_disjoint {g:Graph 11}{r:W}{m:W→W}(hm:Matching g (some r) m)
    {a b:Edge}(ha:a.1<a.2)(hb:b.1<b.2)(hne:a≠b)
    (h1:m a.1=a.2)(h2:m b.1=b.2) : disjointEdge a b=true := by
  obtain ⟨x,y⟩:=a
  obtain ⟨u,v⟩:=b
  change x<y at ha
  change u<v at hb
  change m x=y at h1
  change m u=v at h2
  have hxy: x≠y:=ne_of_lt ha
  have huv:u≠v:=ne_of_lt hb
  have hy:=mate_symm hm hxy h1
  have hv:=mate_symm hm huv h2
  simp only [disjointEdge,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro he
    change x=u at he
    have he':y=v:=h1.symm.trans ((congrArg m he).trans h2)
    exact hne (Prod.ext he he')
  · intro he
    change x=v at he
    have he':y=u:=h1.symm.trans ((congrArg m he).trans hv)
    exact lt_asymm ha (by rwa [←he',←he] at hb)
  · intro he
    change y=u at he
    have he':x=v:=hy.symm.trans ((congrArg m he).trans h2)
    exact lt_asymm ha (by rwa [←he',←he] at hb)
  · intro he
    change y=v at he
    have he':x=u:=hy.symm.trans ((congrArg m he).trans hv)
    exact hne (Prod.ext he' he)

theorem group_mask_partial {g:Graph 11}{r:W}{m:W→W}(hm:Matching g (some r) m)(s p c:Bool) :
    maskFor (fun e=>m e.1==e.2) (groupEdges s p c)∈partialMasks (groupEdges s p c) := by
  obtain ⟨hn,ho⟩:=groups_order s p c
  apply partial_mask_mem _ _ hn
  intro a ha b hb hne h1 h2
  exact matched_disjoint hm (ho a ha) (ho b hb) hne (beq_iff_eq.mp h1) (beq_iff_eq.mp h2)

def groupMask (G:Graph 11)(s p c:Bool) : Nat := maskFor (fun e=>G.adj e.1 e.2) (groupEdges s p c)

theorem group_union {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M)(c:Bool) :
    ∃ a∈partialMasks (groupEdges s p c),∃ b∈partialMasks (groupEdges s p c),groupMask G s p c=a|||b := by
  let f:=fun e:Edge=>M 2 e.1==e.2
  let k:=fun e:Edge=>M 3 e.1==e.2
  refine ⟨maskFor f _,group_mask_partial (h.matching 2) s p c,maskFor k _,group_mask_partial (h.matching 3) s p c,?_⟩
  rw [maskFor_or]
  unfold groupMask
  apply maskFor_congr
  intro e he
  obtain ⟨a,b⟩:=e
  have ho: a<b := (groups_order s p c).2 _ he
  have hbase:=((groups_exact s p c a b ho).mp he).2.2
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq,f,k]
  constructor
  · intro hE; exact h.rest a b hE hbase
  · rintro (he|he)
    · have hd:some (r 2)≠some a:=by
        intro hr;exact (ne_of_lt ho) (((h.matching 2).1 _ hr).symm.trans he)
      simpa [he] using ((h.matching 2).2 a hd).2.2
    · have hd:some (r 3)≠some a:=by
        intro hr;exact (ne_of_lt ho) (((h.matching 3).1 _ hr).symm.trans he)
      simpa [he] using ((h.matching 3).2 a hd).2.2

#print axioms group_mask_partial
#print axioms group_union
#print axioms readMask_encode
end
end LovaszMin.ElevenMasks
