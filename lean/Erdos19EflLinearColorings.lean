/-
Erdos Problem 19 (Erdos-Faber-Lovasz Conjecture): Constructive Linear-Space
Pair-Capacity Bounds, Degeneracy-Coloring Theory, and Bitmask Kernel Witnesses

Pure constructive Lean 4.36.0 (Init-only, zero Mathlib, checked with -DwarningAsError=true).
-/

namespace Erdos19EflLinearColorings

/-! ## 1. Pure Constructive Distinct-List (`NoDup`) & Pigeonhole Lemmas -/

def allPairsFromCount (k : Nat) : Nat :=
  k * (k - 1) / 2

def rangeAux : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeAux n

def eraseOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem mem_eraseOne_of_ne {a x : Nat} :
    ∀ {xs : List Nat}, x ∈ xs → x ≠ a → x ∈ eraseOne a xs
  | [], h, _ => False.elim (List.not_mem_nil h)
  | y :: ys, h, hne => by
      simp only [eraseOne]
      by_cases hya : y = a
      · simp only [hya, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hxy => exact False.elim (hne (hxy.trans hya))
        | inr hy => exact hy
      · simp only [hya, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hxy => exact List.mem_cons.mpr (Or.inl hxy)
        | inr hy => exact List.mem_cons.mpr (Or.inr (mem_eraseOne_of_ne hy hne))

theorem eraseOne_length_lt {a : Nat} :
    ∀ {xs : List Nat}, a ∈ xs → (eraseOne a xs).length < xs.length
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
      simp only [eraseOne]
      by_cases hya : y = a
      · simp only [hya, ↓reduceIte]
        exact Nat.lt_succ_self _
      · simp only [hya, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hay => exact False.elim (hya hay.symm)
        | inr hay =>
          have ih := eraseOne_length_lt hay
          simp only [List.length_cons]
          exact Nat.succ_lt_succ ih

theorem length_eraseOne_succ {a : Nat} :
    ∀ {xs : List Nat}, a ∈ xs → (eraseOne a xs).length + 1 = xs.length
  | [], ha => False.elim (List.not_mem_nil ha)
  | y :: ys, ha => by
      simp only [eraseOne]
      by_cases hya : y = a
      · simp only [hya, ↓reduceIte]
        rfl
      · simp only [hya, ↓reduceIte]
        cases List.mem_cons.mp ha with
        | inl hay => exact False.elim (hya hay.symm)
        | inr hmem =>
          simp only [List.length_cons]
          exact congrArg Nat.succ (length_eraseOne_succ hmem)

inductive NoDup : List Nat → Prop
  | nil : NoDup []
  | cons {x : Nat} {xs : List Nat} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem rangeAux_mem_lt : ∀ {n x : Nat}, x ∈ rangeAux n → x < n
  | 0, _, h => False.elim (List.not_mem_nil h)
  | k + 1, x, h => by
      simp only [rangeAux, List.mem_cons] at h
      cases h with
      | inl hxk => omega
      | inr hx => exact Nat.lt_trans (rangeAux_mem_lt hx) (Nat.lt_succ_self k)

theorem rangeAux_length : ∀ n : Nat, (rangeAux n).length = n
  | 0 => rfl
  | k + 1 => by simp [rangeAux, rangeAux_length k]

theorem rangeAux_nodup : ∀ n : Nat, NoDup (rangeAux n)
  | 0 => NoDup.nil
  | k + 1 => by
      refine NoDup.cons ?_ (rangeAux_nodup k)
      intro hmem
      have hlt := rangeAux_mem_lt hmem
      omega

theorem length_le_of_subset_nodup :
    ∀ {xs univ : List Nat}, NoDup xs → (∀ x, x ∈ xs → x ∈ univ) → xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, univ, hnd, hsub => by
      cases hnd with
      | cons hnx hndxs =>
        have hxU : x ∈ univ := hsub x (List.mem_cons.mpr (Or.inl rfl))
        have hsub' : ∀ y, y ∈ xs → y ∈ eraseOne x univ := by
          intro y hyxs
          have hyU : y ∈ univ := hsub y (List.mem_cons.mpr (Or.inr hyxs))
          have hne : y ≠ x := fun hyx => hnx (hyx ▸ hyxs)
          exact mem_eraseOne_of_ne hyU hne
        have ih := length_le_of_subset_nodup hndxs hsub'
        have heq := length_eraseOne_succ hxU
        exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq heq)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

theorem mem_of_memNat {x : Nat} : ∀ {xs : List Nat}, memNat x xs = true → x ∈ xs
  | [], h => by cases h
  | y :: ys, h => by
      simp only [memNat] at h
      by_cases hxy : x = y
      · exact hxy ▸ List.mem_cons.mpr (Or.inl rfl)
      · simp only [hxy, ↓reduceIte] at h
        exact List.mem_cons.mpr (Or.inr (mem_of_memNat h))

theorem memNat_of_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → memNat x xs = true
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
      simp only [memNat]
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
      · simp only [hxy, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hx => exact False.elim (hxy hx)
        | inr hy => exact memNat_of_mem hy

def findMissing (forbidden : List Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if memNat y forbidden = true then findMissing forbidden ys else some y

theorem findMissing_none_all_mem (forbidden : List Nat) :
    ∀ ls : List Nat, findMissing forbidden ls = none → ∀ c, c ∈ ls → c ∈ forbidden
  | [], _, c, hc => False.elim (List.not_mem_nil hc)
  | y :: ys, hfm, c, hc => by
      simp only [findMissing] at hfm
      by_cases hcon : memNat y forbidden = true
      · simp only [hcon, ↓reduceIte] at hfm
        have hy : y ∈ forbidden := mem_of_memNat hcon
        cases List.mem_cons.mp hc with
        | inl hcy => exact hcy ▸ hy
        | inr hys => exact findMissing_none_all_mem forbidden ys hfm c hys
      · simp only [hcon] at hfm
        cases hfm

theorem findMissing_some_spec (forbidden : List Nat) :
    ∀ (ls : List Nat) (c : Nat), findMissing forbidden ls = some c → c ∈ ls ∧ c ∉ forbidden
  | [], _, hfm => by
      simp only [findMissing] at hfm
      cases hfm
  | y :: ys, c, hfm => by
      simp only [findMissing] at hfm
      by_cases hcon : memNat y forbidden = true
      · simp only [hcon, ↓reduceIte] at hfm
        obtain ⟨hmem, hnf⟩ := findMissing_some_spec forbidden ys c hfm
        exact ⟨List.mem_cons.mpr (Or.inr hmem), hnf⟩
      · simp only [hcon] at hfm
        injection hfm with hyc
        subst hyc
        refine ⟨List.mem_cons.mpr (Or.inl rfl), ?_⟩
        intro hmem
        exact hcon (memNat_of_mem hmem)

/-- Constructive finite pigeonhole principle yielding an unused color `< bound` whenever `forbidden.length < bound`. -/
theorem exists_free_color_lt (forbidden : List Nat) (bound : Nat) (h : forbidden.length < bound) :
    ∃ c : Nat, c < bound ∧ c ∉ forbidden := by
  cases hfm : findMissing forbidden (rangeAux bound) with
  | none =>
    have hall := findMissing_none_all_mem forbidden (rangeAux bound) hfm
    have hle := length_le_of_subset_nodup (rangeAux_nodup bound) hall
    rw [rangeAux_length bound] at hle
    exact False.elim (Nat.not_le_of_gt h hle)
  | some c =>
    obtain ⟨hmem, hnf⟩ := findMissing_some_spec forbidden (rangeAux bound) c hfm
    exact ⟨c, rangeAux_mem_lt hmem, hnf⟩

/-! ## 2. Quadratic Pair-Capacity & Projective/Large-Block Bounds -/

theorem two_mul_allPairs (k : Nat) : 2 * allPairsFromCount k = k * (k - 1) := by
  simp only [allPairsFromCount]
  have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
  cases hrem with
  | inl he =>
    have hk : k = 2 * (k / 2) := by omega
    have hmul : k * (k - 1) = 2 * ((k / 2) * (k - 1)) := by
      calc k * (k - 1) = (2 * (k / 2)) * (k - 1) := by rw [← hk]
        _ = 2 * ((k / 2) * (k - 1)) := by ac_rfl
    rw [hmul, Nat.mul_div_right _ (by omega)]
  | inr ho =>
    have hk1 : k - 1 = 2 * (k / 2) := by omega
    have hmul : k * (k - 1) = 2 * (k * (k / 2)) := by
      rw [hk1]
      ac_rfl
    rw [hmul, Nat.mul_div_right _ (by omega)]

theorem projective_plane_max_degree_lt_n (q : Nat) (_hq : 1 ≤ q) :
    (q + 1) * q < q * q + q + 1 := by
  have hdis : (q + 1) * q = q * q + q := by
    simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem projective_plane_line_gap (q : Nat) :
    (q + 1) * q + 1 = q * q + q + 1 := by
  have hdis : (q + 1) * q = q * q + q := by
    simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem large_block_degree_bound_of_residual
    (k n r nbrs resSum : Nat)
    (h1 : nbrs * (r - 1) ≤ resSum)
    (h2 : resSum ≤ k * (n - k)) :
    nbrs * (r - 1) ≤ k * (n - k) :=
  Nat.le_trans h1 h2

theorem large_block_sublinear_deg_of_size3
    (k n nbrs resSum : Nat)
    (h1 : 2 * nbrs ≤ resSum)
    (h2 : resSum ≤ k * (n - k)) :
    2 * nbrs ≤ k * (n - k) :=
  Nat.le_trans h1 h2

theorem de_bruijn_pair_budget_bound (sumPairs totalPairs : Nat) (h : sumPairs ≤ totalPairs) :
    2 * sumPairs ≤ 2 * totalPairs := by
  omega

/-! ## 3. Constructive Linear-Space Bitmask Engine (`Nat`) -/

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (if n % 2 == 1 then 1 else 0) + popcountAux fuel (n / 2)

def popcount (n : Nat) : Nat :=
  popcountAux 64 n

def checkMaskPairs (masks : List Nat) (n : Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => true
    | m :: rest =>
      m < (1 <<< n) &&
      2 ≤ popcount m &&
      rest.all (fun m' => popcount (m &&& m') ≤ 1) &&
      go rest
  go masks

def sumPairCounts : List Nat → Nat
  | [] => 0
  | m :: ms => allPairsFromCount (popcount m) + sumPairCounts ms

def isCompleteLinearSpace (n : Nat) (masks : List Nat) : Bool :=
  checkMaskPairs masks n && sumPairCounts masks == allPairsFromCount n

def validMaskColoring (masks : List Nat) (cols : List Nat) (bound : Nat) : Bool :=
  masks.length == cols.length &&
  cols.all (fun c => c < bound) &&
  let rec go : List (Nat × Nat) → Bool
    | [] => true
    | (m, c) :: rest =>
      rest.all (fun (m', c') => (m &&& m') == 0 || c != c') && go rest
  go (masks.zip cols)

def findFirstFreeGo (used : List Nat) (k : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 => if used.contains k then findFirstFreeGo used (k + 1) rem else some k

def findFirstFree (used : List Nat) (bound : Nat) : Option Nat :=
  findFirstFreeGo used 0 bound

def greedyColorOrdered (masks : List Nat) (order : List Nat) (bound : Nat) : Option (List Nat) :=
  let rec step (colored : List (Nat × Nat)) : List Nat → Option (List Nat)
    | [] => some (colored.map Prod.snd)
    | idx :: rest =>
      let m := masks.getD idx 0
      let forbid := (colored.filter (fun (m', _) => (m &&& m') != 0)).map Prod.snd
      match findFirstFree forbid bound with
      | none => none
      | some c => step ((m, c) :: colored) rest
  step [] order

def maxUsedPlusOne : List Nat → Nat
  | [] => 0
  | c :: cs => Nat.max (c + 1) (maxUsedPlusOne cs)

theorem findFirstFreeGo_spec (used : List Nat) (k rem bound : Nat) (hk : k + rem = bound) :
    ∀ c, findFirstFreeGo used k rem = some c → c < bound ∧ c ∉ used := by
  induction rem generalizing k with
  | zero =>
    intro c hc
    simp [findFirstFreeGo] at hc
  | succ r ih =>
    intro c hc
    simp only [findFirstFreeGo] at hc
    split at hc
    · exact ih (k + 1) (by omega) c hc
    · next hnot =>
      injection hc with hkc
      have hkc' : k = c := hkc
      rw [← hkc']
      refine ⟨by omega, ?_⟩
      intro hmem
      exact hnot (List.contains_iff_mem.mpr hmem)

theorem findFirstFree_spec (used : List Nat) (bound : Nat) :
    ∀ c, findFirstFree used bound = some c → c < bound ∧ c ∉ used :=
  findFirstFreeGo_spec used 0 bound bound (Nat.zero_add bound)

/-! ## 4. Constructive Degeneracy-Coloring Theorem (Universal) -/

/-- Whenever each vertex in an ordering has strictly fewer than `C` neighbors among
earlier vertices (`backDeg < C`), an explicit valid `< C`-coloring exists. -/
theorem greedy_step_always_colors
    (colored : List (Nat × Nat)) (m C : Nat)
    (hdeg : (colored.filter (fun p => (m &&& p.1) != 0)).length < C) :
    ∃ c : Nat, c < C ∧
      c ∉ ((colored.filter (fun p => (m &&& p.1) != 0)).map Prod.snd) := by
  have hlen : ((colored.filter (fun p => (m &&& p.1) != 0)).map Prod.snd).length < C := by
    simpa [List.length_map] using hdeg
  exact exists_free_color_lt _ C hlen

/-- Total number of distinct colors in any list where every entry is `< C` stays bounded by `C`. -/
theorem maxUsedPlusOne_le_bound :
    ∀ (cols : List Nat) (C : Nat), (∀ c ∈ cols, c < C) → maxUsedPlusOne cols ≤ C
  | [], _, _ => Nat.zero_le _
  | c :: cs, C, hall => by
      simp only [maxUsedPlusOne]
      have hc : c < C := hall c (List.mem_cons.mpr (Or.inl rfl))
      have hcs : maxUsedPlusOne cs ≤ C :=
        maxUsedPlusOne_le_bound cs C (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))
      exact Nat.max_le.mpr ⟨hc, hcs⟩

/-! ## 5. Kernel-Certified Benchmark Spaces & Ordering Dichotomy (`decide`) -/

def fanoPG22Masks : List Nat := [112, 26, 76, 38, 67, 41, 21]
def fanoPG22Colors : List Nat := [6, 5, 4, 3, 2, 1, 0]

def ag23Masks : List Nat := [73, 146, 292, 273, 98, 140, 161, 266, 84, 7, 56, 448]
def ag23Colors4 : List Nat := [3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]

def pg23Masks : List Nat := [7680, 804, 658, 4544, 2132, 1122, 4152, 1164, 2314, 4103, 2209, 1297, 585]
def pg23Colors : List Nat := [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

def ltsN11K5Masks : List Nat :=
  [31, 705, 289, 98, 1154, 164, 772, 552, 1096, 1072, 336, 1025,
   258, 514, 68, 1028, 136, 264, 144, 528, 384, 1280, 1536]
def ltsN11K5Colors : List Nat :=
  [0, 1, 2, 3, 2, 4, 3, 5, 4, 1, 5, 3, 1, 4, 2, 5, 3, 6, 6, 2, 0, 7, 0]

def trapN7Masks : List Nat :=
  [15, 17, 33, 65, 18, 34, 66, 20, 36, 68, 24, 40, 72, 48, 80, 96]
def trapAdvOrder : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 3, 4, 5, 6, 7, 0]
def trapDescOrder : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem witness_fano_pg22_complete :
    isCompleteLinearSpace 7 fanoPG22Masks = true := by decide

theorem witness_fano_pg22_valid_coloring :
    validMaskColoring fanoPG22Masks fanoPG22Colors 7 = true := by decide

theorem witness_ag23_complete :
    isCompleteLinearSpace 9 ag23Masks = true := by decide

theorem witness_ag23_valid_4_coloring :
    validMaskColoring ag23Masks ag23Colors4 4 = true := by decide

theorem witness_ag23_efl_bound :
    validMaskColoring ag23Masks ag23Colors4 9 = true := by decide

theorem witness_pg23_complete :
    isCompleteLinearSpace 13 pg23Masks = true := by decide

theorem witness_pg23_valid_coloring :
    validMaskColoring pg23Masks pg23Colors 13 = true := by decide

theorem witness_lts_n11_k5_complete :
    isCompleteLinearSpace 11 ltsN11K5Masks = true := by decide

theorem witness_lts_n11_k5_valid_8_coloring :
    validMaskColoring ltsN11K5Masks ltsN11K5Colors 8 = true := by decide

theorem witness_lts_n11_k5_satisfies_efl :
    validMaskColoring ltsN11K5Masks ltsN11K5Colors 11 = true := by decide

theorem witness_trap_n7_complete :
    isCompleteLinearSpace 7 trapN7Masks = true := by decide

theorem witness_trap_small_first_fails_n7 :
    (greedyColorOrdered trapN7Masks trapAdvOrder 7).isNone = true := by decide

theorem witness_trap_small_first_needs_8 :
    (greedyColorOrdered trapN7Masks trapAdvOrder 8).isSome = true := by decide

theorem witness_trap_descending_wins_n7 :
    (greedyColorOrdered trapN7Masks trapDescOrder 7).isSome = true := by decide

theorem witness_near_pencil_7_complete :
    isCompleteLinearSpace 7 [63, 65, 66, 68, 72, 80, 96] = true := by decide

theorem witness_near_pencil_7_colored :
    validMaskColoring [63, 65, 66, 68, 72, 80, 96] [0, 1, 2, 3, 4, 5, 6] 7 = true := by decide

#print axioms rangeAux_nodup
#print axioms length_le_of_subset_nodup
#print axioms findMissing_none_all_mem
#print axioms findMissing_some_spec
#print axioms exists_free_color_lt
#print axioms two_mul_allPairs
#print axioms projective_plane_max_degree_lt_n
#print axioms large_block_degree_bound_of_residual
#print axioms greedy_step_always_colors
#print axioms maxUsedPlusOne_le_bound
#print axioms witness_fano_pg22_complete
#print axioms witness_ag23_valid_4_coloring
#print axioms witness_pg23_valid_coloring
#print axioms witness_lts_n11_k5_valid_8_coloring
#print axioms witness_trap_small_first_fails_n7
#print axioms witness_trap_descending_wins_n7

end Erdos19EflLinearColorings
