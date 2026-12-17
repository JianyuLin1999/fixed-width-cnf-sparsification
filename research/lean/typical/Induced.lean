import Typical

/-!
# A finite induced-subinstance dictionary

The covering design is fixed before the input. All induced pieces are
sound, and the only possible omissions are larger than the cutoff j.
-/

namespace Typical.Induced
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k j t M : ℕ}

def masks (n t : ℕ) : Finset (Point n) := univ.powersetCard t

theorem mem_masks {x : Point n} : x ∈ masks n t ↔ x.card = t := by
  simp [masks]

@[simp] theorem card_masks (n t : ℕ) : (masks n t).card = n.choose t := by
  simp [masks]

theorem extend (x : Point n) (hs : x.card ≤ j) (hj : j ≤ n) :
    ∃ y ∈ masks n j, x ⊆ y := by
  have hc : j-x.card ≤ xᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨z,hz⟩ := powersetCard_nonempty.mpr hc
  obtain ⟨hsub,he⟩ := mem_powersetCard.mp hz
  have hd : Disjoint x z := disjoint_left.mpr fun _ hx hv => (mem_compl.mp (hsub hv)) hx
  exact ⟨x ∪ z, mem_masks.mpr (by rw [card_union_of_disjoint hd,he]; omega), subset_union_left⟩

/-- Every j-set lies in at least binom(n-j,t-j) masks. -/
theorem contain (hjt : j ≤ t) (x : Point n) (hx : x.card = j) :
    (n-j).choose (t-j) ≤ ((masks n t).filter fun y => x ⊆ y).card := by
  let A := xᶜ.powersetCard (t-j)
  have hc : A.card = (n-j).choose (t-j) := by
    rw [show A = _ from rfl, card_powersetCard, card_compl, Fintype.card_fin, hx]
  rw [← hc]
  have hd {z : Point n} (hz : z ∈ A) : Disjoint x z :=
    disjoint_left.mpr fun _ h hv => mem_compl.mp ((mem_powersetCard.mp hz).1 hv) h
  apply card_le_card_of_injOn (fun z => x ∪ z)
  · intro z hz
    apply mem_filter.mpr
    refine ⟨mem_masks.mpr ?_, subset_union_left⟩
    rw [card_union_of_disjoint (hd hz), (mem_powersetCard.mp hz).2,hx]
    omega
  · intro z hz w hw he
    change x ∪ z = x ∪ w at he
    ext i
    by_cases h : i ∈ x
    · exact iff_of_false (disjoint_left.mp (hd hz) h) (disjoint_left.mp (hd hw) h)
    · have hi : i ∈ x ∪ z ↔ i ∈ x ∪ w := by rw [he]
      simpa [h] using hi

def omissions (n t M : ℕ) (x : Point n) : Finset (Fin M → Point n) :=
  (probes M (masks n t)).filter fun y => ∀ i, ¬ x ⊆ y i

theorem omission_count (hjt : j ≤ t) (x : Point n) (hx : x.card = j) (M : ℕ) :
    (omissions n t M x).card ≤ (n.choose t - (n-j).choose (t-j))^M := by
  have eq : omissions n t M x = probes M ((masks n t).filter fun y => ¬ x ⊆ y) := by
    ext y
    simp [omissions, forall_and]
  rw [eq, card_probes]
  apply Nat.pow_le_pow_left
  have h := contain hjt x hx
  have p := card_filter_add_card_filter_not (s := masks n t) (fun y => x ⊆ y)
  rw [card_masks] at p
  omega

/-- Exact finite union bound with no asymptotic approximation. -/
theorem design (hjt : j ≤ t) (htn : t ≤ n)
    (h : n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M) :
    ∃ A ⊆ masks n t, A.card ≤ M ∧ ∀ x : Point n, x.card ≤ j → ∃ z ∈ A, x ⊆ z := by
  let bad := (masks n j).biUnion (omissions n t M)
  have hc : bad.card < (probes M (masks n t)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    calc
      _ ≤ ∑ _x ∈ masks n j, (n.choose t - (n-j).choose (t-j))^M :=
        sum_le_sum fun x hx => omission_count hjt x (mem_masks.mp hx) M
      _ < _ := by rw [sum_const, smul_eq_mul, card_masks, card_probes, card_masks]; exact h
  obtain ⟨y,hy,hgood⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨univ.image y, ?_, card_image_le.trans (by simp), ?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_probes.mp hy i
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := extend x hx (hjt.trans htn)
    have hh : ¬ ∀ i, ¬ z ⊆ y i := by
      intro hbad
      exact hgood (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,hbad⟩⟩)
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨y i, mem_image_of_mem _ (mem_univ _), hxz.trans hi⟩

def piece (a : Point n) (H : Graph n k) : Finset (Point n) :=
  (solutions (edges n k) H).filter fun x => x ⊆ a

def dictionary (n k t : ℕ) : Dictionary n :=
  (masks n t).biUnion fun a => (edges n k a).powerset.image (piece a)

theorem piece_restrict (a : Point n) (H : Graph n k) :
    piece a (H ∩ edges n k a) = piece a H := by
  ext x
  rw [piece, piece, mem_filter, mem_filter, clique_iff, clique_iff]
  exact ⟨fun h => ⟨fun z hz => (mem_inter.mp (h.1 z hz)).1, h.2⟩,
    fun h => ⟨fun z hz => mem_inter.mpr ⟨h.1 z hz, mem_filter.mpr
      ⟨mem_univ _, hz.trans h.2⟩⟩, h.2⟩⟩

theorem piece_mem {a : Point n} (ha : a ∈ masks n t) (H : Graph n k) :
    piece a H ∈ dictionary n k t :=
  mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨H ∩ edges n k a,
    mem_powerset.mpr inter_subset_right, piece_restrict a H⟩⟩

theorem dictionary_card (n k t : ℕ) :
    (dictionary n k t).card ≤ n.choose t * 2^(t.choose k) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ masks n t, 2^(t.choose k) := by
      apply sum_le_sum
      intro a ha
      exact card_image_le.trans (by rw [card_powerset,edges_card,mem_masks.mp ha])
    _ = _ := by simp

def tail (j : ℕ) (H : Graph n k) : Finset (Point n) :=
  (solutions (edges n k) H).filter fun x => j < x.card

/-- One fixed family of masks is shared by every input H. -/
theorem design_cover (hjt : j ≤ t) (htn : t ≤ n)
    (h : n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M)
    (k : ℕ) :
    ∃ A ⊆ masks n t, A.card ≤ M ∧ ∀ H : Graph n k,
      ∃ B ⊆ dictionary n k t, B.card ≤ M ∧
        B.biUnion id ⊆ solutions (edges n k) H ∧
        solutions (edges n k) H \ B.biUnion id ⊆ tail j H ∧
        B = A.image (fun a => piece a H) := by
  obtain ⟨A,ha,hc,hcov⟩ := design hjt htn h
  refine ⟨A,ha,hc,fun H => ?_⟩
  let B := A.image fun a => piece a H
  refine ⟨B,?_,card_image_le.trans hc,?_,?_,rfl⟩
  · intro W hw
    obtain ⟨a,ham,rfl⟩ := mem_image.mp hw
    exact piece_mem (ha ham) H
  · intro x hx
    obtain ⟨W,hw,hxw⟩ := mem_biUnion.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hxw).1
  · intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    apply mem_filter.mpr
    refine ⟨hs,?_⟩
    by_contra! hx
    obtain ⟨a,ham,hxa⟩ := hcov x hx
    exact hn (mem_biUnion.mpr ⟨piece a H, mem_image_of_mem _ ham,
      mem_filter.mpr ⟨hs,hxa⟩⟩)

theorem finite_upper (hjt : j ≤ t) (htn : t ≤ n)
    (h : n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M)
    {δ : ℝ} {H : Graph n k}
    (htail : ((tail j H).card : ℝ) ≤ δ * (solutions (edges n k) H).card) :
    represents (dictionary n k t) M δ (solutions (edges n k) H) := by
  obtain ⟨_,_,_,works⟩ := design_cover hjt htn h k
  obtain ⟨B,hb,hc,hs,hmiss,_⟩ := works H
  refine ⟨B,hb,hc,?_⟩
  rw [distance, sdiff_eq_empty_iff_subset.mpr hs, card_empty, add_zero]
  exact (Nat.cast_le.mpr (card_le_card hmiss)).trans htail

/-! ## A transparent sufficient condition and the bit budget -/

theorem choose_ratio_lower (hn : 0 < n) (hjt : j ≤ t) (htn : t ≤ n) :
    (((t+1-j : ℕ) : ℝ) / n)^j ≤ ((n-j).choose (t-j) : ℝ) / n.choose t := by
  have h1 : (t+1-j)^j * n.choose j ≤ t.choose j * n^j := by
    have a := Nat.pow_sub_le_descFactorial t j
    have b := Nat.descFactorial_le_pow n j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at a b
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos j)
    calc
      _ = (t+1-j)^j * (j.factorial * n.choose j) := by ring
      _ ≤ (j.factorial * t.choose j) * n^j := Nat.mul_le_mul a b
      _ = _ := by ring
  have h2 : (t+1-j)^j * n.choose t ≤ (n-j).choose (t-j) * n^j := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hjt.trans htn))
    calc
      _ = n.choose t * ((t+1-j)^j * n.choose j) := by ring
      _ ≤ n.choose t * (t.choose j * n^j) := Nat.mul_le_mul_left _ h1
      _ = _ := by rw [← mul_assoc, Nat.choose_mul hjt, mul_assoc]
  have h3 : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos htn
  rw [div_pow, div_le_div_iff₀ (by positivity) h3]
  exact_mod_cast h2

theorem design_condition (hn : 0 < n) (hjt : j ≤ t) (htn : t ≤ n)
    (h : (j : ℝ) * Real.log n < M * (((t+1-j : ℕ) : ℝ)/n)^j) :
    n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M := by
  have hpt := Nat.choose_pos htn
  have hpn : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n.choose t := by exact_mod_cast hpt
  let r := ((n-j).choose (t-j) : ℝ) / n.choose t
  have hsmall : (n-j).choose (t-j) ≤ n.choose t := by
    obtain ⟨x,hx⟩ := powersetCard_nonempty.mpr
      (show j ≤ (univ : Point n).card by simpa using hjt.trans htn)
    exact (contain hjt x (mem_powersetCard.mp hx).2).trans
      ((card_filter_le _ _).trans_eq (card_masks _ _))
  have hmiss : ((n.choose t - (n-j).choose (t-j) : ℕ) : ℝ) / n.choose t ≤ Real.exp (-r) := by
    rw [Nat.cast_sub hsmall, sub_div, div_self hp.ne']
    change 1-r ≤ _
    linarith [Real.add_one_le_exp (-r)]
  have hbig : (n.choose j : ℝ) < Real.exp (M*r) := by
    calc
      _ ≤ (n : ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
      _ = Real.exp (j * Real.log (n : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hpn]
      _ < _ := Real.exp_lt_exp.mpr (h.trans_le
        (mul_le_mul_of_nonneg_left (choose_ratio_lower hn hjt htn) (by positivity)))
  have h1 : ((n.choose j : ℝ) * ((n.choose t - (n-j).choose (t-j) : ℕ) : ℝ)^M) /
      (n.choose t : ℝ)^M < 1 := by
    rw [mul_div_assoc, ← div_pow]
    calc
      _ ≤ (n.choose j : ℝ) * Real.exp (-r)^M := by gcongr
      _ < Real.exp (M*r) * Real.exp (-r)^M :=
        mul_lt_mul_of_pos_right hbig (by positivity)
      _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero]
  rw [div_lt_iff₀ (by positivity), one_mul] at h1
  exact_mod_cast h1

theorem ratio_upper_nat (ht : t ≤ n) (k : ℕ) :
    t.choose k * n^k ≤ n.choose k * t^k := by
  have d : t.descFactorial k * n^k ≤ n.descFactorial k * t^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a : (t-k) * n ≤ (n-k) * t := by
        by_cases h : k ≤ t
        · have hn := h.trans ht
          zify [h,hn]
          nlinarith
        · simp [Nat.sub_eq_zero_of_le (not_le.mp h).le]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc
        _ = ((t-k)*n) * (t.descFactorial k * n^k) := by ring
        _ ≤ ((n-k)*t) * (n.descFactorial k * t^k) := Nat.mul_le_mul a ih
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at d
  exact Nat.le_of_mul_le_mul_left d (Nat.factorial_pos k)

theorem dictionary_bits (hn : 0 < n) (ht : t ≤ n) {u : ℝ}
    (hu : (t : ℝ) ≤ u*n) (k : ℕ) :
    ((dictionary n k t).card : ℝ) ≤ (2 : ℝ)^((n : ℝ) + u^k * n.choose k) := by
  have hcard : (dictionary n k t).card ≤ 2^(n + t.choose k) := by
    rw [pow_add]
    exact (dictionary_card _ _ _).trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow n t))
  have hlo : (t.choose k : ℝ) * (n : ℝ)^k ≤ (n.choose k : ℝ) * (t : ℝ)^k :=
    by exact_mod_cast ratio_upper_nat ht k
  have hratio : (t.choose k : ℝ) ≤ u^k * n.choose k := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (n : ℝ)^k)
    calc
      _ ≤ _ := hlo
      _ ≤ (n.choose k : ℝ) * (u * n)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu k) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  apply (Nat.cast_le.mpr hcard : ((dictionary n k t).card : ℝ) ≤ _).trans
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- At zero rate the one-mask construction gives an exact union using
one piece and a dictionary of at most 2^(n choose k) members. -/
theorem full_input (n k : ℕ) (hM : 0 < M) :
    (dictionary n k n).card ≤ 2^(n.choose k) ∧
    ∀ H : Graph n k, represents (dictionary n k n) M 0 (solutions (edges n k) H) := by
  refine ⟨by simpa using dictionary_card n k n, ?_⟩
  intro H
  have ht : tail n H = ∅ := by
    apply filter_false_of_mem
    intro x _
    exact not_lt.mpr (by simpa using card_le_univ x)
  apply finite_upper (j := n) le_rfl le_rfl
  · simp [zero_pow hM.ne']
  · simp [ht]

def largeTail (n k j : ℕ) (δ : ℝ) : Finset (Graph n k) :=
  univ.filter fun H => δ * (solutions (edges n k) H).card < ((tail j H).card : ℝ)

/-- The probability of success is at least one minus the single tail event. -/
theorem cover_probability (hjt : j ≤ t) (htn : t ≤ n)
    (h : n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M)
    (k : ℕ) (δ : ℝ) :
    1 - prob (largeTail n k j δ) ≤ prob (successes (edges n k) (dictionary n k t) M δ) := by
  let A := largeTail n k j δ
  let B := successes (edges n k) (dictionary n k t) M δ
  have hi : univ ⊆ B ∪ A := by
    intro H _
    by_cases he : ((tail j H).card : ℝ) ≤ δ * (solutions (edges n k) H).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,finite_upper hjt htn h he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_le.mp he⟩)
  apply sub_le_iff_le_add.mpr
  rw [← prob_univ (E := Edge n k)]
  unfold prob
  rw [← add_div]
  have hc := (card_le_card hi).trans (card_union_le B A)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem metadata_small (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ ε * n.choose k := by
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε
  filter_upwards [large.eventually (eventually_ge_atTop (4 * (k.factorial : ℝ))),
    eventually_ge_atTop (2*k)] with n h hn
  have low : n^2 ≤ 4 * (k.factorial * n.choose k) := by
    calc
      _ ≤ (2*(n+1-k))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4 * (n+1-k)^2 := by ring
      _ ≤ 4 * (n+1-k)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial n k).trans_eq
        (Nat.descFactorial_eq_factorial_mul_choose n k))
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 4 * ((k.factorial : ℝ) * n.choose k) := by rw [← sq]; exact_mod_cast low
    _ = (4 * (k.factorial : ℝ)) * n.choose k := by ring
    _ ≤ ε * n * n.choose k := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end
end Typical.Induced
