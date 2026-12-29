import ProfileRealPowerNative

namespace SparsePartition.RealPower

def FNat (m p x : ℕ) : ℕ := (x*(m-x))^p

def rowCostNat (p k m a z d e : ℕ) : ℕ :=
  let t := k-a/m-1
  FNat m p z+(t-e)*FNat m p d+e*FNat m p (d+1)

def lowValuesNat (p k m a : ℕ) : List ℕ :=
  (if a=k*m then [0] else []) ++ (rows k m a).map (fun (z,d,e)=>rowCostNat p k m a z d e)

def valuesNat (p k m a : ℕ) : List ℕ := lowValuesNat p k m a ++ lowValuesNat p k m (k*m-a)
def minimumNat (p k m a : ℕ) : Option ℕ :=
  if a≤k*m then (valuesNat p k m a).min? else none
def maxValuesNat (p k m : ℕ) : List ℕ := (List.range (k*m+1)).filterMap (minimumNat p k m)
def maximumNat (p k m : ℕ) : Option ℕ := (maxValuesNat p k m).max?

lemma FNat_cast {m p x : ℕ} (hx : x≤m) : (↑(FNat m p x):ℝ)=F m p x := by
  unfold FNat F g
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hx,Real.rpow_natCast]

lemma rowCostNat_cast {p k m a z d e : ℕ} (hm : m>0) (h : rowOK k m a z d e) :
    (↑(rowCostNat p k m a z d e):ℝ)=rowCost p k m a z d e := by
  have hz : z≤m := by have := h.2.1; omega
  have hd : 2*d≤m := h.2.2.1
  have hd' : d≤m := by omega
  have hd1 : d+1≤m := by omega
  unfold rowCostNat rowCost
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    FNat_cast hz,FNat_cast hd',FNat_cast hd1,Nat.cast_add,Nat.cast_one]

lemma lowValuesNat_cast (p k m a : ℕ) (hm : 0<m) :
    (lowValuesNat p k m a).map (fun n:ℕ => (n:ℝ)) = lowValues p k m a := by
  unfold lowValuesNat lowValues
  rw [List.map_append,List.map_map]
  have hpure : (if a=k*m then [0] else ([]:List ℕ)).map (fun n:ℕ=>(n:ℝ)) =
      (if a=k*m then [0] else ([]:List ℝ)) := by split <;> simp
  rw [hpure]
  congr 1
  apply List.map_congr_left
  rintro ⟨z,d,e⟩ h
  have h' : (z,d,e)∈(List.range (m/2+1)).filterMap (rowOf k m a) := h
  obtain ⟨u,_,hu⟩ := List.mem_filterMap.mp h'
  exact rowCostNat_cast hm (rowOf_sound hu).2

lemma valuesNat_cast (p k m a : ℕ) (hm : 0<m) :
    (valuesNat p k m a).map (fun n:ℕ => (n:ℝ)) = values p k m a := by
  simp only [valuesNat,values,List.map_append,lowValuesNat_cast p k m _ hm]

lemma min_cast (l : List ℕ) : (l.map (fun n:ℕ => (n:ℝ))).min? =
    l.min?.map (fun n:ℕ => (n:ℝ)) := by
  by_cases h : l=[]
  · simp [h]
  let n := l.min h
  have hn : l.min?=some n := List.min?_eq_some_min h
  have hs := List.min?_eq_some_iff.mp hn
  rw [hn,Option.map_some]
  apply List.min?_eq_some_iff.mpr
  constructor
  · exact List.mem_map.mpr ⟨n,hs.1,rfl⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact_mod_cast hs.2 _ hv

lemma max_cast (l : List ℕ) : (l.map (fun n:ℕ => (n:ℝ))).max? =
    l.max?.map (fun n:ℕ => (n:ℝ)) := by
  by_cases h : l=[]
  · simp [h]
  let n := l.max h
  have hn : l.max?=some n := List.max?_eq_some_max h
  have hs := List.max?_eq_some_iff.mp hn
  rw [hn,Option.map_some]
  apply List.max?_eq_some_iff.mpr
  constructor
  · exact List.mem_map.mpr ⟨n,hs.1,rfl⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact_mod_cast hs.2 _ hv

theorem minimumNat_cast (p k m a : ℕ) (hm : m>0) :
    minimumValue p k m a=(minimumNat p k m a).map (fun n:ℕ => (n:ℝ)) := by
  unfold minimumValue minimumNat
  split
  · rw [←valuesNat_cast p k m a hm,min_cast]
  · rfl

lemma maxValuesNat_cast (p k m : ℕ) (hm : m>0) :
    (maxValuesNat p k m).map (fun n:ℕ => (n:ℝ)) = maxValues p k m := by
  have aux (l : List ℕ) :
      (l.filterMap (minimumNat p k m)).map (fun n:ℕ => (n:ℝ)) =
        l.filterMap (minimumValue p k m) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons,minimumNat_cast p k m a hm]
      cases h : minimumNat p k m a <;> simp [h,ih]
  exact aux (List.range (k*m+1))

theorem maximumNat_cast (p k m : ℕ) (hm : m>0) :
    maximumValue p k m=(maximumNat p k m).map (fun n:ℕ => (n:ℝ)) := by
  unfold maximumValue maximumNat
  rw [←maxValuesNat_cast p k m hm,max_cast]

-- Real native theorem above only p≥1; these exact examples are integer.
example : minimumNat 1 3 4 6=some 4 := by decide
example : minimumNat 3 2 9 4=some 5488 := by decide
example : minimumNat 3 2 9 19=none := by decide
example : minimumNat 7 1 9 18=none := by decide
example : minimumNat 3 2 9 18=some 0 := by decide
example : ¬(minimumNat 3 2 9 4=some 6344) := by decide

#print axioms minimumNat_cast
#print axioms maximumNat_cast
end SparsePartition.RealPower
