import InducedLimit

/-!
# The upper tail of the size of a uniformly chosen solution

Draw a uniform host first, then an independent uniform choice among its
solutions. Conditioning the host to contain more edges only increases
the denominator in this second choice. The resulting one-sided estimate
avoids a separate concentration argument for the number of solutions.
-/

namespace Typical.Induced
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k j : ℕ}

/-- We sum over hosts, leaving the constant 2^V out of the denominator. -/
def wt (k : ℕ) (x : Point n) : ℝ :=
  ∑ H : Graph n k with edges n k x ⊆ H, ((solutions (edges n k) H).card : ℝ)⁻¹

theorem wt_nonneg (k : ℕ) (x : Point n) : 0 ≤ wt k x :=
  sum_nonneg fun _ _ => by positivity

theorem solution_mono {H H' : Graph n k} (h : H ⊆ H') :
    solutions (edges n k) H ⊆ solutions (edges n k) H' := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans h⟩

theorem edges_mono {x y : Point n} (h : y ⊆ x) : edges n k y ⊆ edges n k x := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans h⟩

/-- Each host accepting x has 2^d distinct images accepting y, where d
counts the additional edges forced by x. Images from different hosts
are disjoint, and every image has at most as many solutions as its source. -/
theorem wt_restrict (hk : 0 < k) {x y : Point n} (h : y ⊆ x) :
    (2 : ℝ)^(edges n k x \ edges n k y).card * wt k x ≤ wt k y := by
  let D := edges n k x \ edges n k y
  let A := (univ : Finset (Graph n k)).filter fun H => edges n k x ⊆ H
  let B := (univ : Finset (Graph n k)).filter fun H => edges n k y ⊆ H
  let f := fun z : Graph n k × Graph n k => z.1 \ z.2
  let g := fun H : Graph n k => ((solutions (edges n k) H).card : ℝ)⁻¹
  have hd {H : Graph n k} (hh : H ∈ A) : D ⊆ H := sdiff_subset.trans (mem_filter.mp hh).2
  have sub : (A ×ˢ D.powerset).image f ⊆ B := by
    intro H hh
    obtain ⟨⟨J,R⟩,hm,rfl⟩ := mem_image.mp hh
    obtain ⟨hj,hr⟩ := mem_product.mp hm
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro e he
    exact mem_sdiff.mpr ⟨(mem_filter.mp hj).2 (edges_mono h he),
      fun hh' => (mem_sdiff.mp (mem_powerset.mp hr hh')).2 he⟩
  have recover (z : Graph n k × Graph n k) (hz : z ∈ A ×ˢ D.powerset) :
      (f z ∪ D, (f z ∪ D) \ f z) = z := by
    obtain ⟨J,R⟩ := z
    obtain ⟨hj,hr⟩ := mem_product.mp hz
    have hs : R ⊆ D := mem_powerset.mp hr
    have eq : f (J,R) ∪ D = J := by
      apply Subset.antisymm (union_subset sdiff_subset (hd hj))
      intro e he
      by_cases hx : e ∈ R
      · exact mem_union_right _ (hs hx)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hx⟩)
    rw [eq]
    exact Prod.ext rfl (Finset.sdiff_sdiff_eq_self (hs.trans (hd hj)))
  have inj : Set.InjOn f (↑(A ×ˢ D.powerset)) := by
    intro z hz z' hz' he
    exact (recover z hz).symm.trans (by rw [he]; exact recover z' hz')
  calc
    _ = ∑ z ∈ A ×ˢ D.powerset, g z.1 := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_sum]
      rfl
    _ ≤ ∑ z ∈ A ×ˢ D.powerset, g (f z) := by
      apply sum_le_sum
      intro z _
      have hp : (0 : ℝ) < (solutions (edges n k) (f z)).card :=
        Nat.cast_pos.mpr (card_pos.mpr (empty_clique hk _))
      exact inv_anti₀ hp (Nat.cast_le.mpr (card_le_card (solution_mono sdiff_subset)))
    _ = ∑ H ∈ (A ×ˢ D.powerset).image f, g H := (sum_image inj).symm
    _ ≤ ∑ H ∈ B, g H := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold g; positivity)
    _ = wt k y := rfl

theorem wt_insert (hk : 0 < k) {y : Point n} {v : Fin n}
    (hv : v ∉ y) (hj : j ≤ y.card) :
    (2 : ℝ)^(j.choose (k-1)) * wt k (insert v y) ≤ wt k y := by
  have hsub : y ⊆ insert v y := subset_insert _ _
  have hh := wt_restrict hk hsub
  rw [card_sdiff_of_subset (edges_mono hsub), edges_card, edges_card, card_insert_of_notMem hv] at hh
  have he : (y.card+1).choose k - y.card.choose k = y.card.choose (k-1) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.choose_succ_succ, Nat.succ_sub_one]
    omega
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.choose_le_choose _ hj))
    (wt_nonneg _ _)).trans hh

theorem wt_sum (k : ℕ) (T : Finset (Point n)) :
    ∑ x ∈ T, wt k x = ∑ H : Graph n k,
      ((T.filter fun x => edges n k x ⊆ H).card : ℝ) / (solutions (edges n k) H).card := by
  unfold wt
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem wt_total (n : ℕ) (hk : 0 < k) :
    ∑ x : Point n, wt k x = (2 : ℝ)^(Fintype.card (Edge n k)) := by
  rw [wt_sum]
  calc
    _ = ∑ _H : Graph n k, (1 : ℝ) := by
      apply sum_congr rfl
      intro H _
      exact div_self (Nat.cast_ne_zero.mpr (card_pos.mpr (empty_clique hk H)).ne')
    _ = _ := by simp [Graph, Fintype.card_finset]

/-- Count one deletion certificate per large set. The same bound works
for arbitrary finite vertex sets and nonnegative point weights. -/
theorem sum_delete {V : Type*} [Fintype V] [DecidableEq V]
    (j : ℕ) (L : Finset (Finset V)) (a : Finset V → ℝ) (c : ℝ)
    (ha : ∀ x, 0 ≤ a x)
    (hl : ∀ x : Finset V, j ≤ x.card → x ∈ L)
    (local_le : ∀ (y : Finset V) (v : V), v ∉ y → j ≤ y.card → c * a (insert v y) ≤ a y) :
    c * (∑ x : Finset V with j < x.card, a x) ≤
      Fintype.card V * ∑ y ∈ L, a y := by
  let P := L ×ˢ (univ : Finset V)
  let f := fun z : Finset V × V => insert z.2 z.1
  let g := fun x : Finset V => ∑ z ∈ P.filter (fun z => f z = x), a z.1
  have row (x : Finset V) (hx : j < x.card) : c * a x ≤ g x := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < x.card by omega)
    let y := x.erase v
    have hy : j ≤ y.card := by unfold y; rw [card_erase_of_mem hv]; omega
    have hp : (y,v) ∈ P.filter (fun z => f z = x) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hl _ hy, mem_univ _⟩,insert_erase hv⟩
    have hu := local_le _ _ (notMem_erase v x) hy
    rw [insert_erase hv] at hu
    have hs : a y ≤ g x := by
      unfold g
      exact single_le_sum (f := fun z : Finset V × V => a z.1) (fun z _ => ha z.1) hp
    exact hu.trans hs
  have hg (x : Finset V) : 0 ≤ g x := sum_nonneg (fun z _ => ha z.1)
  rw [mul_sum]
  calc
    _ ≤ ∑ x : Finset V with j < x.card, g x := by
      apply sum_le_sum
      intro x hx
      exact row x (mem_filter.mp hx).2
    _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)
    _ = ∑ z ∈ P, a z.1 := sum_fiberwise P f (fun z => a z.1)
    _ = _ := by
      unfold P
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum]

theorem wt_delete (hk : 0 < k) (j : ℕ) (L : Finset (Point n))
    (hl : ∀ x : Point n, j ≤ x.card → x ∈ L) :
    (2 : ℝ)^(j.choose (k-1)) * (∑ x : Point n with j < x.card, wt k x) ≤
      n * ∑ y ∈ L, wt k y := by
  simpa only [Fintype.card_fin] using sum_delete j L (wt k) ((2 : ℝ)^(j.choose (k-1)))
    (wt_nonneg k) hl (fun _ _ hv hj => wt_insert hk hv hj)

def totalTail (n k j : ℕ) : ℝ := ∑ x : Point n with j < x.card, wt k x
def loss (n k j : ℕ) : ℝ := (n : ℝ) / 2^(j.choose (k-1))

theorem totalTail_eq (n k j : ℕ) :
    totalTail n k j = ∑ H : Graph n k,
      ((tail j H).card : ℝ) / (solutions (edges n k) H).card := by
  rw [totalTail, wt_sum]
  apply sum_congr rfl
  intro H _
  have he : ((univ : Finset (Point n)).filter fun x => j < x.card).filter
      (fun x => edges n k x ⊆ H) = tail j H := by
    ext x
    simp [tail, solutions, and_comm]
  rw [he]

/-- Iterate from a lower cutoff j. Larger sets force at least the same
number of additional edges at each subsequent deletion. -/
theorem totalTail_bound (n : ℕ) (hk : 0 < k) (j t : ℕ) :
    totalTail n k (j+t) ≤ loss n k j ^ (t+1) * (2 : ℝ)^(Fintype.card (Edge n k)) := by
  have hstep (a : ℕ) (hj : j ≤ a) (L : Finset (Point n))
      (hl : ∀ x : Point n, a ≤ x.card → x ∈ L) :
      totalTail n k a ≤ loss n k j * ∑ y ∈ L, wt k y := by
    rw [loss, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    have hu : (2 : ℝ)^(j.choose (k-1)) ≤ 2^(a.choose (k-1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose _ hj)
    exact (mul_le_mul_of_nonneg_right hu
      (show 0 ≤ totalTail n k a from sum_nonneg fun _ _ => wt_nonneg _ _)).trans
      (wt_delete hk a L hl)
  induction t with
  | zero =>
    have h := hstep j le_rfl univ (fun _ _ => mem_univ _)
    rw [wt_total n hk] at h
    simpa only [Nat.add_zero, Nat.zero_add, pow_one] using h
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    apply (hstep _ (by omega) ((univ : Finset (Point n)).filter fun x => j+t < x.card)
      (fun x hx => mem_filter.mpr ⟨mem_univ _,by omega⟩)).trans
    exact mul_le_mul_of_nonneg_left ih (by unfold loss; positivity)

/-- Markov applied to the fraction of solutions, with the actual
host-dependent denominator. No lower bound on that denominator is needed. -/
theorem largeTail_bound (n : ℕ) (hk : 0 < k) (j t : ℕ) {δ : ℝ} (hd : 0 < δ) :
    prob (largeTail n k (j+t) δ) ≤ loss n k j ^ (t+1) / δ := by
  have hmass : δ * ((largeTail n k (j+t) δ).card : ℝ) ≤ totalTail n k (j+t) := by
    rw [totalTail_eq]
    calc
      _ = ∑ _H ∈ largeTail n k (j+t) δ, δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ largeTail n k (j+t) δ,
          ((tail (j+t) H).card : ℝ) / (solutions (edges n k) H).card := by
        apply sum_le_sum
        intro H hH
        apply (le_div_iff₀ _).mpr
        · exact (mem_filter.mp hH).2.le
        · exact Nat.cast_pos.mpr (card_pos.mpr (empty_clique hk H))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [prob, div_le_div_iff₀ (by positivity) hd, mul_comm]
  exact hmass.trans (totalTail_bound n hk j t)

/-! ## Turning the finite estimate into a vanishing upper tail -/

theorem cutoff_edges (hk : 2 ≤ k) {γ β : ℝ} (hg : 1 < γ) (hb : γ < β) :
    ∀ᶠ n : ℕ in atTop, γ * Real.log n ≤
      Real.log 2 * (((cutoff k β n).choose (k-1)) : ℝ) := by
  have hmargin := (scale_top hk).const_mul_atTop (sub_pos.mpr hb)
  filter_upwards [hmargin.eventually (eventually_ge_atTop (((k-1:ℕ) : ℝ))),
    (scale_top hk).eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hm hs hn
  let r := scale k n
  let j := cutoff k β n
  let p := k-1
  have hfloor : β * r < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (j : ℝ) + 1 ≤ ((j+1-p : ℕ) : ℝ) + p := by
    exact_mod_cast (show j+1 ≤ j+1-p+p by omega)
  have hcut : γ * r ≤ ((j+1-p : ℕ) : ℝ) := by
    change (p : ℝ) ≤ (β-γ) * r at hm
    linarith
  have hp : 0 < p := by unfold p; omega
  have hγ : 0 < γ := by linarith
  have hr : 0 < r := hs
  have hc : γ * r^p ≤ (p.factorial : ℝ) * (j.choose p : ℝ) := by
    calc
      _ ≤ γ^p * r^p := mul_le_mul_of_nonneg_right (le_self_pow₀ hg.le hp.ne') (by positivity)
      _ = (γ * r)^p := (mul_pow _ _ _).symm
      _ ≤ (((j+1-p : ℕ) : ℝ))^p := pow_le_pow_left₀ (by positivity) hcut p
      _ ≤ _ := by
        exact_mod_cast (Nat.pow_sub_le_descFactorial j p).trans_eq (Nat.descFactorial_eq_factorial_mul_choose j p)
  have hf : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have htwo := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hid : r^p = (p.factorial : ℝ) / Real.log 2 * Real.log n := scale_power hk hn
  rw [hid] at hc
  apply le_of_mul_le_mul_left _ hf
  have hh := mul_le_mul_of_nonneg_left hc htwo.le
  rw [show Real.log 2 * (γ * (p.factorial / Real.log 2 * Real.log n)) =
      (p.factorial : ℝ) * (γ * Real.log n) by field_simp] at hh
  exact hh.trans_eq (mul_left_comm _ _ _)

theorem power_loss (hk : 2 ≤ k) {γ β : ℝ} (hg : 1 < γ) (hb : γ < β) :
    ∀ᶠ n : ℕ in atTop, loss n k (cutoff k β n) ≤ (n : ℝ)^(-(γ-1)) := by
  filter_upwards [cutoff_edges hk hg hb, eventually_gt_atTop (0 : ℕ)] with n he hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [loss, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (n : ℝ) / Real.exp (γ * Real.log n) :=
      div_le_div_of_nonneg_left hn'.le (by positivity) (Real.exp_le_exp.mpr he)
    _ = _ := by
      rw [mul_comm γ, ← Real.rpow_def_of_pos hn', show -(γ-1) = 1-γ by ring,
        Real.rpow_sub hn', Real.rpow_one]

theorem largeTail_tendsto (hk : 2 ≤ k) {δ : ℝ} (hd : 0 < δ) (β : ℝ) (hb : 1 < β) :
    Tendsto (fun n => prob (largeTail n k (cutoff k β n) δ)) atTop (𝓝 0) := by
  obtain ⟨γ,hg,hb'⟩ := exists_between hb
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hg)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const δ
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    unfold prob
    positivity
  · filter_upwards [power_loss hk hg hb'] with n hn
    have hu := largeTail_bound n (by omega : 0 < k) (cutoff k β n) 0 hd
    rw [Nat.add_zero, Nat.zero_add, pow_one] at hu
    exact hu.trans (div_le_div_of_nonneg_right hn hd.le)

/-- Unconditional upper bound at every positive rate with any fixed
positive relative tolerance. The dictionary is fixed before the input. -/
theorem upper_positive {M : ℕ → ℕ} {α δ ε : ℝ}
    (hk : 2 ≤ k) (ha : 0 < α) (hd : 0 < δ) (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    ∃ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 1) :=
  typical_upper hk ha he hM rate (largeTail_tendsto hk hd)

/-- A stronger upper-tail estimate on the full exp(-c r log n) scale.
The tolerance may depend on n. -/
theorem largeTail_exponential (hk : 2 ≤ k) {β : ℝ} (hb : 1 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      prob (largeTail n k (cutoff k β n) δ) ≤
        (n : ℝ)^(-(c * scale k n)) / δ := by
  obtain ⟨b,hb₀,hb₁⟩ := exists_between hb
  obtain ⟨γ,hg₀,hg₁⟩ := exists_between hb₀
  refine ⟨(γ-1)*(β-b), mul_pos (sub_pos.mpr hg₀) (sub_pos.mpr hb₁), ?_⟩
  filter_upwards [power_loss hk hg₀ hg₁, (scale_top hk).eventually_gt_atTop 0,
    eventually_ge_atTop (1 : ℕ)] with n hl hs hn
  intro δ hd
  let j := cutoff k b n
  let t := cutoff k β n - j
  have hj : j ≤ cutoff k β n := Nat.floor_mono (mul_le_mul_of_nonneg_right hb₁.le hs.le)
  have hsum : j+t = cutoff k β n := Nat.add_sub_of_le hj
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlen : (β-b) * scale k n ≤ ((t+1 : ℕ) : ℝ) := by
    have hj' : (j : ℝ) ≤ b * scale k n := Nat.floor_le (mul_pos (by linarith) hs).le
    have ht' : β * scale k n < ((cutoff k β n) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hsum, Nat.cast_add] at ht'
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  rw [← hsum]
  apply (largeTail_bound n (by omega : 0 < k) j t hd).trans
  apply div_le_div_of_nonneg_right _ hd.le
  apply (pow_le_pow_left₀ (by unfold loss; positivity) hl (t+1)).trans
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n)]
  apply Real.rpow_le_rpow_of_exponent_le h1
  linarith [mul_le_mul_of_nonneg_left hlen (sub_pos.mpr hg₀).le]

/-! ## One dictionary sequence with vanishing slack -/

private theorem diagonal {Q : ℕ → ℕ → Prop}
    (h : ∀ i, ∀ᶠ n : ℕ in atTop, Q i n) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ ∀ᶠ n : ℕ in atTop, Q (i n) n := by
  let feasible := fun n => (range (n+1)).filter fun i => Q i n
  let choice := fun n => if hn : (feasible n).Nonempty then (feasible n).max' hn else 0
  have ready (i : ℕ) : ∀ᶠ n : ℕ in atTop, i ∈ feasible n := by
    filter_upwards [h i, eventually_ge_atTop i] with n hq hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),hq⟩
  refine ⟨choice, tendsto_atTop.mpr ?_, ?_⟩
  · intro i
    filter_upwards [ready i] with n hn
    rw [show choice n = (feasible n).max' ⟨i,hn⟩ by unfold choice; rw [dif_pos ⟨i,hn⟩]]
    exact le_max' _ _ hn
  · filter_upwards [ready 0] with n hn
    have hmem : choice n ∈ feasible n := by
      unfold choice
      rw [dif_pos ⟨0,hn⟩]
      exact max'_mem _ _
    exact (mem_filter.mp hmem).2

theorem prob_le_one (I : Finset (Graph n k)) : prob I ≤ 1 := by
  rw [← prob_univ (E := Edge n k)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_univ _)))
    (by positivity)

theorem success_mono {D : Dictionary n} {M : ℕ} {δ δ' : ℝ} (hd : δ ≤ δ') :
    prob (successes (edges n k) D M δ) ≤ prob (successes (edges n k) D M δ') := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro H hh
  obtain ⟨A,ha,hc,he⟩ := (mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_univ _,A,ha,hc,he.trans (mul_le_mul_of_nonneg_right hd (by positivity))⟩

theorem upper_zero {M : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n) (k : ℕ) :
    ∃ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*0)+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) ε)) atTop (𝓝 1) := by
  refine ⟨fun n => dictionary n k n, ?_, ?_⟩
  · filter_upwards [hM] with n hn
    apply (Nat.cast_le.mpr (full_input n k hn).1 :
      ((dictionary n k n).card : ℝ) ≤ _).trans
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, mul_zero, Real.exp_zero]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · apply tendsto_const_nhds.congr'
    filter_upwards [hM] with n hn
    have h : successes (edges n k) (dictionary n k n) (M n) 0 = univ :=
      eq_univ_of_forall fun H => mem_filter.mpr ⟨mem_univ _,(full_input n k hn).2 H⟩
    apply le_antisymm _ (prob_le_one _)
    have hle := success_mono (D := dictionary n k n) (k := k) (M := M n) he.le
    rwa [h, prob_univ] at hle

/-- The dictionary upper half of Theorem 1 for uniform positive inputs,
including α = 0. One sequence of dictionaries works for every fixed
positive error level. Even a suitable vanishing error is possible. -/
theorem upper_sharp {M : ℕ → ℕ} {α : ℝ}
    (hk : 2 ≤ k) (ha : 0 ≤ α) (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    ∃ (D : ∀ n, Dictionary n) (η : ℕ → ℝ), (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+η n) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (η n))) atTop (𝓝 1) ∧
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 1) := by
  let slack := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hs : ∀ i, 0 < slack i := fun i => by unfold slack; positivity
  have all (i : ℕ) : ∃ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+slack i) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (slack i))) atTop (𝓝 1) := by
    rcases ha.eq_or_lt with h | h
    · subst α
      exact upper_zero (hs i) hM k
    · exact upper_positive hk h (hs i) (hs i) hM rate
  choose A hcard hprob using all
  have both (i : ℕ) : ∀ᶠ n : ℕ in atTop,
      ((A i n).card : ℝ) ≤ (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+slack i) * n.choose k) ∧
        1 - slack i ≤ prob (successes (edges n k) (A i n) (M n) (slack i)) :=
    (hcard i).and ((hprob i).eventually_const_le (sub_lt_self 1 (hs i)))
  obtain ⟨i,hi,hu⟩ := diagonal both
  let D := fun n => A (i n) n
  let η := fun n => slack (i n)
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
  have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_zero] at ht'
  have result : Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (η n))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds
      (hu.mono fun _ h => h.2) (Eventually.of_forall fun _ => prob_le_one _)
  refine ⟨D,η,fun n => hs (i n), ht, hu.mono (fun _ h => h.1),result,?_⟩
  intro δ hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' result tendsto_const_nhds
  · filter_upwards [ht.eventually_le_const hd] with n hn
    exact success_mono hn
  · exact Eventually.of_forall fun _ => prob_le_one _

end
end Typical.Induced
