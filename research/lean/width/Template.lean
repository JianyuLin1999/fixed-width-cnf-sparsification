import Rate
import Restore

/-!
# Finite template sampling

A template can depend on several independent block seeds.  The set of
exceptional templates may depend on the output formula.  The underlying
template experiment and its pushforward to assignments stay fixed.
-/

namespace Flagship.Template
open Finset Rate
open scoped Classical
noncomputable section

variable {Ω W : Type*} {T : Finset Ω} {V : Finset W} {k m : ℕ}

def frac (T : Finset Ω) (p : Ω → Prop) : ℝ :=
  ((T.filter p).card : ℝ) / T.card

theorem frac_nonneg (T : Finset Ω) (p : Ω → Prop) : 0 ≤ frac T p := by
  unfold frac
  positivity

theorem frac_sum (T : Finset Ω) (p : Ω → Prop) :
    frac T p = (∑ w ∈ T, if p w then (1 : ℝ) else 0) / T.card := by
  rw [sum_boole, frac]

theorem frac_le_one (ht : T.Nonempty) (p : Ω → Prop) : frac T p ≤ 1 := by
  have hp : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  rw [frac, div_le_iff₀ hp, one_mul]
  exact_mod_cast card_filter_le T p

theorem product_average (T : Finset Ω) (V : Finset W) (A : Ω → W → Prop) :
    frac (T ×ˢ V) (fun z => A z.1 z.2) = (∑ u ∈ T, frac V (A u)) / T.card := by
  rw [frac_sum, sum_product, card_product, Nat.cast_mul]
  simp_rw [frac_sum V]
  rw [← sum_div]
  ring

theorem good_bad_bound (ht : T.Nonempty) (hv : V.Nonempty)
    (A : Ω → W → Prop) (bad : Ω → Prop) {b d : ℝ} (hd : 0 ≤ d)
    (exceptional : frac T bad ≤ b)
    (good : ∀ u ∈ T, ¬ bad u → frac V (A u) ≤ d) :
    frac (T ×ˢ V) (fun z => A z.1 z.2) ≤ b + d := by
  have hp : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  rw [product_average, div_le_iff₀ hp, add_mul]
  have hx : (∑ u ∈ T, if bad u then (1 : ℝ) else 0) ≤ b * T.card :=
    (div_le_iff₀ hp).mp ((frac_sum _ _).symm.le.trans exceptional)
  calc
    _ ≤ ∑ u ∈ T, ((if bad u then (1 : ℝ) else 0) + d) := by
      apply sum_le_sum
      intro u hu
      split
      · exact (frac_le_one hv (A u)).trans (le_add_of_nonneg_right hd)
      · rw [zero_add]
        exact good u hu (by assumption)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm d]
      exact add_le_add_left hx _

def slots (k : ℕ) : ℕ := k / 1000

def exceptionalBound (k m : ℕ) : ℝ :=
  (2 : ℝ)^(-((m : ℝ) * (k : ℝ)^2 / 256000))

theorem slots_lower (hk : 2000 ≤ k) :
    (k : ℝ) ≤ 2000 * (slots k : ℝ) := by
  have : k ≤ 2000 * slots k := by unfold slots; omega
  exact_mod_cast this

theorem cutoff_le (hk : 2000 ≤ k) (m : ℕ) :
    Restore.cutoff k (m * slots k) ≤ exceptionalBound k m := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  rw [Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left (slots_lower hk)
    (show (0 : ℝ) ≤ m * (k : ℝ) by positivity)
  linarith

theorem combine_errors (hk : 2000 ≤ k) (hm : 0 < m) :
    exceptionalBound k m + Restore.cutoff k (m * slots k) ≤
      pieceMass (1/512000) k m := by
  have hk' : (2000 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hbig : (4000000 : ℝ) ≤ m * (k : ℝ)^2 := by
    calc
      (4000000 : ℝ) = 1 * (2000 : ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr
  apply (add_le_add_right (cutoff_le hk m) (exceptionalBound k m)).trans
  rw [← two_mul, exceptionalBound]
  rw [show (2 : ℝ) * 2 ^ (-((m : ℝ) * (k : ℝ)^2 / 256000)) =
      (2 : ℝ) ^ (1 + -((m : ℝ) * (k : ℝ)^2 / 256000)) by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- From the two template estimates to Theorem 1 on a fixed input.
The witness for badness is chosen separately for each G. -/
theorem onePiece_of_templates (hk : 2000 ≤ k) (hm : 0 < m)
    (ht : T.Nonempty) (hv : V.Nonempty)
    {F : CNF (size k m)} (read : Ω → W → Assignment (size k m))
    (legal : ∀ u ∈ T, ∀ w ∈ V, read u w ∈ sol F)
    (bounds : ∀ G : CNF (size k m), proper G → width k G → sol G ⊆ sol F →
      ((charged k m G).card : ℝ) ≤ threshold k m →
      ∃ bad : Ω → Prop, frac T bad ≤ exceptionalBound k m ∧
        ∀ u ∈ T, ¬ bad u → frac V (fun w => read u w ∈ sol G) ≤
          Restore.cutoff k (m * slots k)) :
    OnePiece (1/512000) k m F (sampleLaw (ht.product hv) (fun z => read z.1 z.2)) := by
  apply onePiece_of_samples
  · intro z hz
    exact legal _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  · intro G hp hw hs hc
    obtain ⟨bad, he, hg⟩ := bounds G hp hw hs hc
    exact (good_bad_bound ht hv (fun u w => read u w ∈ sol G) bad
      (Restore.cutoff_pos _ _).le he hg).trans (combine_errors hk hm)

/-- Translate the accepted-word bound directly from Restore.density. -/
theorem frac_words {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : (ι → α) → Prop) :
    frac univ p = Restore.density (univ.filter p) := by
  rw [frac, Restore.density, card_univ, Fintype.card_fun, Nat.cast_pow]

/-! ## The two union bounds in Lemma 5 -/

/-- A single bound for selecting exceptional slots or exceptional blocks.
The source sample space need not carry any ordering or multiplicative structure. -/
theorem subset_union {ι : Type*} (T : Finset Ω) (I : Finset ι)
    (bad : Ω → Prop) (event : Finset ι → Ω → Prop) (q : ℕ) {p : ℝ}
    (hp : 0 ≤ p)
    (witness : ∀ u ∈ T, bad u → ∃ S ⊆ I, S.card = q ∧ event S u)
    (each : ∀ S ⊆ I, S.card = q → frac T (event S) ≤ p) :
    frac T bad ≤ (2 : ℝ)^I.card * p := by
  let candidates := I.powersetCard q
  have hcard : candidates.card ≤ 2^I.card := by
    rw [← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have inc : T.filter bad ⊆ candidates.biUnion (fun S => T.filter (event S)) := by
    intro u hu
    obtain ⟨ht, hb⟩ := mem_filter.mp hu
    obtain ⟨S, hi, hs, he⟩ := witness u ht hb
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hi, hs⟩, mem_filter.mpr ⟨ht, he⟩⟩
  have count := (card_le_card inc).trans card_biUnion_le
  calc
    frac T bad ≤ ((∑ S ∈ candidates, (T.filter (event S)).card : ℕ) : ℝ) / T.card :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
    _ = ∑ S ∈ candidates, frac T (event S) := by rw [Nat.cast_sum, sum_div]; rfl
    _ ≤ ∑ _S ∈ candidates, p := by
      apply sum_le_sum
      intro S hs
      exact each S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hp

def half (k : ℕ) : ℕ := (slots k + 1) / 2

/-- The weaker exponent 20 of the fourth-norm proof suffices here. -/
def specifiedBound (k : ℕ) : ℝ :=
  (2 : ℝ)^(-(20 * (k : ℝ) * half k))

def blockBound (k : ℕ) : ℝ :=
  (2 : ℝ)^(-((10 * (k : ℝ) - 1) * slots k))

def fails (free : Ω → Finset (Fin (slots k))) (u : Ω) : Prop :=
  2 * (free u).card < slots k

theorem block_failure (T : Finset Ω) (free : Ω → Finset (Fin (slots k)))
    (each : ∀ S : Finset (Fin (slots k)), S.card = half k →
      frac T (fun u => ∀ j ∈ S, j ∉ free u) ≤ specifiedBound k) :
    frac T (fails free) ≤ blockBound k := by
  apply (subset_union T univ (fails free)
    (fun S u => ∀ j ∈ S, j ∉ free u) (half k)
    (p := specifiedBound k) (by unfold specifiedBound; positivity) _ (fun S _ => each S)).trans
  · rw [card_univ, Fintype.card_fin, specifiedBound, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h : (slots k : ℝ) ≤ 2 * (half k : ℝ) := by
      exact_mod_cast (show slots k ≤ 2 * half k by unfold half; omega)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro u _ h
    have hq : half k ≤ (free u)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      unfold half
      unfold fails at h
      omega
    obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr hq
    exact ⟨S, subset_univ _, (mem_powersetCard.mp hs).2,
      fun _ hj => mem_compl.mp ((mem_powersetCard.mp hs).1 hj)⟩

/-- A uniform product of independent seeds indexed by the blocks. -/
def iid (m : ℕ) (T : Finset Ω) : Finset (Fin m → Ω) :=
  Fintype.piFinset fun _ => T

theorem iid_nonempty (ht : T.Nonempty) (m : ℕ) : (iid m T).Nonempty := by
  obtain ⟨u, hu⟩ := ht
  exact ⟨fun _ => u, Fintype.mem_piFinset.mpr fun _ => hu⟩

theorem frac_of_set (T : Finset Ω) (p : Ω → Prop) (S : Finset Ω)
    (spec : ∀ x, x ∈ S ↔ x ∈ T ∧ p x) : frac T p = (S.card : ℝ) / T.card := by
  have he : T.filter p = S := by
    ext x
    exact mem_filter.trans (spec x).symm
  rw [frac, he]

theorem iid_intersection (ht : T.Nonempty) (S : Finset (Fin m)) (f : Fin m → Ω → Prop) :
    frac (iid m T) (fun w => ∀ i ∈ S, f i (w i)) = ∏ i ∈ S, frac T (f i) := by
  have ht0 : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
  let cond : (Fin m → Ω) → Prop := fun w => ∀ i ∈ S, f i (w i)
  change frac (iid m T) cond = _
  have sets : (iid m T).filter cond =
      Fintype.piFinset (fun i => if i ∈ S then T.filter (f i) else T) := by
    ext w
    rw [mem_filter, iid, Fintype.mem_piFinset, Fintype.mem_piFinset]
    unfold cond
    constructor
    · rintro ⟨hw, hf⟩ i
      by_cases hi : i ∈ S
      · rw [if_pos hi]; exact mem_filter.mpr ⟨hw i, hf i hi⟩
      · rw [if_neg hi]; exact hw i
    · intro hw
      constructor
      · intro i
        specialize hw i
        split at hw
        · exact (mem_filter.mp hw).1
        · exact hw
      · intro i hi
        specialize hw i
        rw [if_pos hi] at hw
        exact (mem_filter.mp hw).2
  have hs : ∀ w, w ∈ Fintype.piFinset (fun i => if i ∈ S then T.filter (f i) else T) ↔
      w ∈ iid m T ∧ cond w := by
    intro w
    rw [← sets, mem_filter]
  rw [frac_of_set _ cond _ hs]
  rw [iid, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib]
  conv_rhs => rw [← univ_inter S, ← prod_ite_mem]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [if_pos hi, frac]
  · simp only [if_neg hi, div_self ht0]

def quarter (m : ℕ) : ℕ := (m + 3) / 4

def fewFree (free : Fin m → Ω → Finset (Fin (slots k))) (u : Fin m → Ω) : Prop :=
  8 * (∑ i, (free i (u i)).card) < m * slots k

/-- Fewer than an eighth of all slots free forces at least a quarter of
the blocks to fail among the light ones. -/
theorem many_failed (light : Finset (Fin m)) (hl : m ≤ 2 * light.card)
    (free : Fin m → Ω → Finset (Fin (slots k))) (u : Fin m → Ω)
    (hbad : fewFree free u) :
    quarter m ≤ (light.filter fun i => fails (free i) (u i)).card := by
  let good := light.filter fun i => ¬ fails (free i) (u i)
  have lo : good.card * slots k ≤ 2 * ∑ i, (free i (u i)).card := by
    calc
      _ = ∑ _i ∈ good, slots k := by simp
      _ ≤ ∑ i ∈ good, 2 * (free i (u i)).card := by
        apply sum_le_sum
        intro i hi
        exact le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ i, 2 * (free i (u i)).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := (mul_sum _ _ _).symm
  have lt : 4 * good.card < m := by
    by_contra! hn
    have hu := Nat.mul_le_mul_right (slots k) hn
    rw [mul_assoc] at hu
    unfold fewFree at hbad
    omega
  have part : (light.filter fun i => fails (free i) (u i)).card + good.card = light.card :=
    card_filter_add_card_filter_not _
  unfold quarter
  omega

theorem tail_numeric (hk : 2000 ≤ k) (m : ℕ) :
    (2 : ℝ)^m * (blockBound k)^(quarter m) ≤ exceptionalBound k m := by
  rw [blockBound, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hk' : (2000 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : (m : ℝ) ≤ 4 * (quarter m : ℝ) := by
    exact_mod_cast (show m ≤ 4 * quarter m by unfold quarter; omega)
  have ht : (1 : ℝ) ≤ slots k := by linarith [slots_lower hk]
  have hsq := mul_le_mul_of_nonneg_left (slots_lower hk) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hs := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (slots k) : (0 : ℝ) ≤ slots k)
  have hb : 4 + (k : ℝ)^2 / 64000 ≤ (10 * (k : ℝ) - 1) * slots k := by linarith
  have hb0 : 0 ≤ (10 * (k : ℝ) - 1) * slots k :=
    le_trans (by positivity : (0 : ℝ) ≤ 4 + (k : ℝ)^2 / 64000) hb
  have hr := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hu := mul_le_mul_of_nonneg_left hq hb0
  linarith

/-- The exceptional probability bound follows from specified-slot estimates
on light blocks and actual independence of the m uniform template seeds. -/
theorem exceptional (hk : 2000 ≤ k) (ht : T.Nonempty)
    (light : Finset (Fin m)) (hl : m ≤ 2 * light.card)
    (free : Fin m → Ω → Finset (Fin (slots k)))
    (each : ∀ i ∈ light, ∀ S : Finset (Fin (slots k)), S.card = half k →
      frac T (fun u => ∀ j ∈ S, j ∉ free i u) ≤ specifiedBound k) :
    frac (iid m T) (fewFree free) ≤ exceptionalBound k m := by
  apply (subset_union (iid m T) light (fewFree free)
    (fun S u => ∀ i ∈ S, fails (free i) (u i)) (quarter m)
    (p := (blockBound k)^(quarter m)) (by unfold blockBound; positivity) _ _).trans
  · apply le_trans _ (tail_numeric hk m)
    apply mul_le_mul_of_nonneg_right _ (by unfold blockBound; positivity)
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    simpa using card_le_univ light
  · intro u _ hu
    obtain ⟨S, hs⟩ := powersetCard_nonempty.mpr (many_failed light hl free u hu)
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
    exact ⟨S, hsub.trans (filter_subset _ _), hc, fun _ hi => (mem_filter.mp (hsub hi)).2⟩
  · intro S hlit hcard
    rw [iid_intersection ht S (fun i => fails (free i)), ← hcard, ← prod_const]
    exact prod_le_prod (fun _ _ => frac_nonneg _ _)
      (fun i hi => block_failure T (free i) (each i (hlit hi)))

/-! ## Deriving the light block count from the charged budget -/

def inBlock (k : ℕ) (i : Fin m) (c : Clause (size k m)) : Prop :=
  ∀ l ∈ c, ((finProdFinEquiv (m := m) (n := height k)).symm l.1).1 = i

def localCharge (k : ℕ) (G : CNF (size k m)) (i : Fin m) : ℕ :=
  ((charged k m G).filter (inBlock k i)).card

def blockBudget (k : ℕ) : ℝ :=
  ((2 : ℝ)^(100*k))⁻¹ * ((height k : ℝ) / k)^k

def light (k m : ℕ) (G : CNF (size k m)) : Finset (Fin m) :=
  univ.filter fun i => (localCharge k G i : ℝ) ≤ 2 * blockBudget k

theorem charge_partition (hk : 0 < k) (G : CNF (size k m)) :
    ∑ i : Fin m, localCharge k G i = (charged k m G).card := by
  have once (c : Clause (size k m)) (h : c ∈ charged k m G) :
      (∑ i : Fin m, if inBlock k i c then 1 else 0) = 1 := by
    obtain ⟨_, he, _, i, hi⟩ := mem_filter.mp h
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < c.card by omega)
    rw [sum_eq_single i]
    · exact if_pos hi
    · intro j _ hj
      exact if_neg fun hh => hj ((hh l hl).symm.trans (hi l hl))
    · simp
  unfold localCharge
  simp_rw [card_filter]
  rw [sum_comm]
  exact (sum_congr rfl once).trans (by simp)

theorem many_light (hk : 0 < k) (G : CNF (size k m))
    (h : ((charged k m G).card : ℝ) ≤ threshold k m) :
    m ≤ 2 * (light k m G).card := by
  let heavy := (univ : Finset (Fin m)).filter fun i =>
    ¬ (localCharge k G i : ℝ) ≤ 2 * blockBudget k
  have hp : 0 < blockBudget k := by
    have := height_pos hk
    unfold blockBudget
    positivity
  have hsum : ∑ i : Fin m, (localCharge k G i : ℝ) = ((charged k m G).card : ℝ) :=
    by exact_mod_cast charge_partition hk G
  have hheavy : (2 * (heavy.card : ℝ)) * blockBudget k ≤ (m : ℝ) * blockBudget k := by
    calc
      _ = ∑ _i ∈ heavy, 2 * blockBudget k := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ heavy, (localCharge k G i : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ ∑ i : Fin m, (localCharge k G i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ threshold k m := hsum.le.trans h
      _ = _ := by rw [threshold, blockBudget, mul_assoc]
  have hc : 2 * heavy.card ≤ m := by exact_mod_cast le_of_mul_le_mul_right hheavy hp
  have hs : (light k m G).card + heavy.card = m := by
    conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
    exact card_filter_add_card_filter_not _
  omega

/-- The entire template-to-law step, given the specified-slot estimate
and the good-template bound. Neither a block tail nor a template tail is
assumed. Free slots are computed locally using the single block seed. -/
theorem onePiece_of_slots (hk : 2000 ≤ k) (hm : 0 < m)
    (ht : T.Nonempty) (hv : V.Nonempty)
    {F : CNF (size k m)} (read : (Fin m → Ω) → W → Assignment (size k m))
    (legal : ∀ u ∈ iid m T, ∀ w ∈ V, read u w ∈ sol F)
    (bounds : ∀ G : CNF (size k m), proper G → width k G → sol G ⊆ sol F →
      ((charged k m G).card : ℝ) ≤ threshold k m →
      ∃ free : Fin m → Ω → Finset (Fin (slots k)),
        (∀ i ∈ light k m G, ∀ S : Finset (Fin (slots k)), S.card = half k →
          frac T (fun u => ∀ j ∈ S, j ∉ free i u) ≤ specifiedBound k) ∧
        (∀ u ∈ iid m T, m * slots k ≤ 8 * (∑ i, (free i (u i)).card) →
          frac V (fun w => read u w ∈ sol G) ≤ Restore.cutoff k (m * slots k))) :
    OnePiece (1/512000) k m F
      (sampleLaw ((iid_nonempty ht m).product hv) (fun z => read z.1 z.2)) := by
  apply onePiece_of_templates hk hm (iid_nonempty ht m) hv read legal
  intro G hp hw hs hc
  obtain ⟨free, he, hg⟩ := bounds G hp hw hs hc
  exact ⟨fewFree free,
    exceptional hk ht _ (many_light (by omega : 0 < k) G hc) free he,
    fun u hu hn => hg u hu (le_of_not_gt hn)⟩

end
end Flagship.Template
