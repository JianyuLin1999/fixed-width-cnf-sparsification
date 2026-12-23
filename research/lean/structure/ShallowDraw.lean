import ShallowPairs

/-!
# A sampling lower bound for a specified pair
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


open Sprinkle Universality

theorem third (ht : T ∈ view H C) (hf : F ⊆ T) (h₂ : F.card = 2) (p : ℝ) :
    coin C p (fun X => ∑ v ∈ T \ F, mark (insert v F ⊆ X)) =
      ((T \ F).card : ℝ) * p^3 := by
  rw [coin_sum (T \ F) C p (fun v X => mark (insert v F ⊆ X))]
  have h (v) (hv : v ∈ T \ F) :
      coin C p (fun X => mark (insert v F ⊆ X)) = p^3 := by
    obtain ⟨hv',hm⟩ := mem_sdiff.mp hv
    rw [coin_subset ((insert_subset_iff.mpr ⟨hv',hf⟩).trans (inside ht)),
      card_insert_of_notMem hm,h₂]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]

theorem half_square (hp : 0 < p) (hp' : p ≤ 1) (hk : 2*k*p = (1:ℝ))
    (hf : F ∈ pairs H C k) :
    p^2/2 ≤ coin C p (fun X => mark (F ∈ layer H X 2)) := by
  obtain ⟨h₂,T,ht,hm,hs⟩ := mem_pairs.mp hf
  have h := coin_mono (W:=C) hp.le hp' fun _ h => include_pair ht hs h₂ h
  rw [coin_subset (hs.trans (inside ht)),h₂,coin_plus,third ht hs h₂] at h
  have hc : ((T \ F).card : ℝ) ≤ k := by
    exact_mod_cast (show (T \ F).card ≤ k from by rw [card_sdiff_of_subset hs]; omega)
  have hw := mul_le_mul_of_nonneg_right hc (show 0 ≤ p^3 by positivity)
  linarith [congrArg (fun z => z*p^2) hk]

theorem mean_size (C : Finset V) (p : ℝ) :
    coin C p (fun X => (X.card : ℝ)) = C.card * p := by
  have h : coin C p (fun X => (X.card : ℝ)) =
      coin C p (fun X => ∑ v ∈ C, mark ({v} ⊆ X)) := by
    unfold coin
    refine sum_congr rfl fun X hx => ?_
    have hs := mem_powerset.mp hx
    have he : C.filter (fun v => {v} ⊆ X) = X := by
      ext v
      simp only [mem_filter,singleton_subset_iff]
      exact and_iff_right_of_imp fun h => hs h
    congr 1
    refine ((sum_boole (R:=ℝ) (fun v => {v} ⊆ X) C).trans (by rw [he])).symm.trans ?_
    refine sum_congr rfl fun v _ => ?_
    by_cases h : {v} ⊆ X <;> simp [h]
  rw [h,coin_sum C C p (fun v X => mark ({v} ⊆ X))]
  have e (v) (hv : v ∈ C) : coin C p (fun X => mark ({v} ⊆ X)) = p := by
    rw [coin_subset (singleton_subset_iff.mpr hv),card_singleton,pow_one]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

end
end Flagship.Containers.Routing.Traces
