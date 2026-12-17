import TunedMix

/-!
# Tails on light blocks with dimension independent of width
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Template
variable {Ω W : Type*} {T : Finset Ω} {V : Finset W}


theorem tail_numeric (a : Valid k d) (m : ℕ) :
    (2 : ℝ)^m * (blockBound k d)^(quarter m) ≤ exceptionalBound k d m := by
  rw [blockBound, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast a.hk
  have hd' : (2000 : ℝ) ≤ d := by exact_mod_cast a.hd
  have hq : (m : ℝ) ≤ 4 * (quarter m : ℝ) := by
    exact_mod_cast (show m ≤ 4 * quarter m by unfold quarter; omega)
  have ht : (1 : ℝ) ≤ slots d := by linarith [slots_lower a.hd]
  have hsq := mul_le_mul_of_nonneg_left (slots_lower a.hd) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hs := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (slots d) : (0 : ℝ) ≤ slots d)
  have hb : 4 + capacity k d / 64000 ≤ (10 * (k : ℝ) - 1) * slots d := by
    linarith only [ht,hsq,hs,capacity_le k d]
  have hb0 : 0 ≤ (10 * (k : ℝ) - 1) * slots d := by
    unfold capacity at hb
    exact le_trans (by positivity) hb
  have hr := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hu := mul_le_mul_of_nonneg_left hq hb0
  linarith only [hr,hu]

/-- The exceptional probability bound follows from specified-slot estimates
on light blocks and actual independence of the m uniform template seeds. -/
theorem exceptional (a : Valid k d) (ht : T.Nonempty)
    (light : Finset (Fin m)) (hl : m ≤ 2 * light.card)
    (free : Fin m → Ω → Finset (Fin (slots d)))
    (each : ∀ i ∈ light, ∀ S : Finset (Fin (slots d)), S.card = half d →
      frac T (fun u => ∀ j ∈ S, j ∉ free i u) ≤ specifiedBound k d) :
    frac (iid m T) (fewFree free) ≤ exceptionalBound k d m := by
  apply (subset_union (iid m T) light (fewFree free)
    (fun S u => ∀ i ∈ S, fails (free i) (u i)) (quarter m)
    (p := (blockBound k d)^(quarter m)) (by unfold blockBound; positivity) _ _).trans
  · apply le_trans _ (tail_numeric a m)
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
def inBlock (k d : ℕ) (i : Fin m) (c : Clause (size k d m)) : Prop :=
  ∀ l ∈ c, ((finProdFinEquiv (m := m) (n := height k d)).symm l.1).1 = i

def localCharge (k d : ℕ) (G : CNF (size k d m)) (i : Fin m) : ℕ :=
  ((charged k d m G).filter (inBlock k d i)).card

def blockBudget (k d : ℕ) : ℝ :=
  ((2 : ℝ)^(100*k))⁻¹ * ((height k d : ℝ) / k)^k

def light (k d m : ℕ) (G : CNF (size k d m)) : Finset (Fin m) :=
  univ.filter fun i => (localCharge k d G i : ℝ) ≤ 2 * blockBudget k d

theorem charge_partition (hk : 0 < k) (G : CNF (size k d m)) :
    ∑ i : Fin m, localCharge k d G i = (charged k d m G).card := by
  have once (c : Clause (size k d m)) (h : c ∈ charged k d m G) :
      (∑ i : Fin m, if inBlock k d i c then 1 else 0) = 1 := by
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

theorem many_light (hk : 0 < k) (G : CNF (size k d m))
    (h : ((charged k d m G).card : ℝ) ≤ threshold k d m) :
    m ≤ 2 * (light k d m G).card := by
  let heavy := (univ : Finset (Fin m)).filter fun i =>
    ¬ (localCharge k d G i : ℝ) ≤ 2 * blockBudget k d
  have hp : 0 < blockBudget k d := by
    have := height_pos hk d
    unfold blockBudget
    positivity
  have hsum : ∑ i : Fin m, (localCharge k d G i : ℝ) = ((charged k d m G).card : ℝ) :=
    by exact_mod_cast charge_partition hk G
  have hheavy : (2 * (heavy.card : ℝ)) * blockBudget k d ≤ (m : ℝ) * blockBudget k d := by
    calc
      _ = ∑ _i ∈ heavy, 2 * blockBudget k d := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ heavy, (localCharge k d G i : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ ∑ i : Fin m, (localCharge k d G i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ threshold k d m := hsum.le.trans h
      _ = _ := by rw [threshold, blockBudget, mul_assoc]
  have hc : 2 * heavy.card ≤ m := by exact_mod_cast le_of_mul_le_mul_right hheavy hp
  have hs : (light k d m G).card + heavy.card = m := by
    conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
    exact card_filter_add_card_filter_not _
  omega

/-- The entire template-to-law step, given the specified-slot estimate
and the good-template bound. Neither a block tail nor a template tail is
assumed. Free slots are computed locally using the single block seed. -/
theorem onePiece_of_slots (a : Valid k d) (hm : 512000 ≤ (m:ℝ)*capacity k d)
    (ht : T.Nonempty) (hv : V.Nonempty)
    {F : CNF (size k d m)} (read : (Fin m → Ω) → W → Assignment (size k d m))
    (legal : ∀ u ∈ iid m T, ∀ w ∈ V, read u w ∈ sol F)
    (bounds : ∀ G : CNF (size k d m), proper G → width k G → sol G ⊆ sol F →
      ((charged k d m G).card : ℝ) ≤ threshold k d m →
      ∃ free : Fin m → Ω → Finset (Fin (slots d)),
        (∀ i ∈ light k d m G, ∀ S : Finset (Fin (slots d)), S.card = half d →
          frac T (fun u => ∀ j ∈ S, j ∉ free i u) ≤ specifiedBound k d) ∧
        (∀ u ∈ iid m T, m * slots d ≤ 8 * (∑ i, (free i (u i)).card) →
          frac V (fun w => read u w ∈ sol G) ≤ Restore.cutoff d (m * slots d))) :
    OnePiece (1/512000) k d m F
      (sampleLaw ((iid_nonempty ht m).product hv) (fun z => read z.1 z.2)) := by
  apply onePiece_of_templates a hm (iid_nonempty ht m) hv read legal
  intro G hp hw hs hc
  obtain ⟨free, he, hg⟩ := bounds G hp hw hs hc
  exact ⟨fewFree free,
    exceptional a ht _ (many_light (by have := a.hk;omega : 0 < k) G hc) free he,
    fun u hu hn => hg u hu (le_of_not_gt hn)⟩


end
end Flagship.Tuned
