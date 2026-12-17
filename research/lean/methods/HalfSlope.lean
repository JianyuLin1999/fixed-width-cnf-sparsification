import HalfEnvelope

/-!
# A unit coordinate bound for the price of an integral cover
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


section
variable {w u : V → ℝ} {v : V}

theorem affine_face (G : Graph V) (h : ∀ i, i ≠ v → w i = u i) :
    price w G =
      w v * (∑ F ∈ G with v ∈ F, ∏ i ∈ F.erase v, u i) +
      price u (G.filter fun F => v ∉ F) := by
  unfold price
  rw [←sum_filter_add_sum_filter_not G (fun F => v ∈ F),mul_sum]
  congr 1
  · refine sum_congr rfl fun F hf => ?_
    rw [←mul_prod_erase F w (mem_filter.mp hf).2]
    congr 1
    exact prod_congr rfl fun i hi => h i (mem_erase.mp hi).1
  · exact sum_congr rfl fun F hf => prod_congr rfl fun i hi => h i
      (fun he => (mem_filter.mp hf).2 (he ▸ hi))

theorem slope (hb : Based H W) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, i ≠ v → w i = u i) :
    value w H ≤ value u H + max (w v - u v) 0 := by
  obtain ⟨G,hg,hc,-⟩ := attained hb u
  let a := ∑ F ∈ G with v ∈ F, ∏ i ∈ F.erase v, u i
  let A := G.filter fun F => v ∉ F
  have h₀ : 0 ≤ a := sum_nonneg fun _ _ => prod_nonneg fun i _ => hu i
  have he : value u H = u v * a + price u A :=
    hc.symm.trans (affine_face G (v := v) (fun _ _ => rfl))
  rw [he]
  have hl : w v - u v ≤ max (w v - u v) 0 := le_max_left _ _
  rcases le_total a 1 with ha|ha
  · refine (min_price hb _ hg).trans ?_
    rw [affine_face G h]
    change w v * a + price u A ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hl h₀,
      mul_le_mul_of_nonneg_left ha (le_max_right (w v - u v) 0)]
  have hk : ∀ E ∈ H, ∃ F ∈ insert {v} A, F.Nonempty ∧ F ⊆ E := by
    intro E hE
    obtain ⟨F,hF,hF'⟩ := hg.1 E hE
    by_cases hv : v ∈ F
    · exact ⟨_,mem_insert_self _ _,singleton_nonempty _,singleton_subset_iff.mpr (hF' hv)⟩
    exact ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨hF,hv⟩),(hg.2 F hF).1,hF'⟩
  have hn : ({v} : Finset V) ∉ A := fun hf => (mem_filter.mp hf).2 (mem_singleton_self _)
  have hA : price w A = price u A :=
    sum_congr rfl fun F hf => prod_congr rfl fun i hi => h i
      (fun he => (mem_filter.mp hf).2 (he ▸ hi))
  refine (pay hb hw hk).trans ?_
  rw [show price w (insert {v} A) = w v + price w A by unfold price; rw [sum_insert hn,prod_singleton],
    hA]
  nlinarith [hu v]

theorem budget (hb : Based H W) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (S : Finset V) (he : ∀ i, i ∉ S → w i = u i) :
    value w H ≤ value u H + ∑ v ∈ S, max (w v - u v) 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have h : w = u := funext fun i => he i (notMem_empty _)
    simp [h]
  | @insert v S hv ih =>
    let z := fun i => if i = v then u i else w i
    have hz (i : V) : 0 ≤ z i := by unfold z; split <;> [exact hu i;exact hw i]
    have hne : ∀ i, i ≠ v → w i = z i := fun i hi => (if_neg hi).symm
    have hsub := ih hz (fun i hi => by
      by_cases h : i = v
      · exact if_pos h
      exact (hne i h).symm.trans (he i (by simp [h,hi])))
    have hsum : (∑ i ∈ S, max (z i - u i) 0) = ∑ i ∈ S, max (w i - u i) 0 :=
      sum_congr rfl fun i hi => by rw [hne i (fun h => hv (h ▸ hi))]
    rw [sum_insert hv]
    have ht := slope hb hz hw hne
    rw [show z v = u v from if_pos rfl] at ht
    linarith
end

end
end Flagship.Containers.Routing.Half
