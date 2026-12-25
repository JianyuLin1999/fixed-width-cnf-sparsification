import SpectrumExcess
import SpectrumModel

/-!
# Lower estimates using any subcollection of the columns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem overlap_bound [Fintype V] (f : Fin n → Finset V)
    (hf : ∀ i, T ≤ ∑ v ∈ f i, w v)
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ v ∈ f i \ f j, w v)
    (ht : 0 ≤ t) (i j : Fin n) :
    mean univ w t (overlap f i j) ≤ exp (-(t*(T+1/4))) := by
  by_cases he : i = j
  · have he' : overlap f i j = fun _ => 0 := by funext X; simp [overlap,he]
    rw [he',fixed]
    exact (exp_pos _).le
  have he' : overlap f i j = absent (f i ∪ f j) := by funext X; simp [overlap,he]
  have hu : f i ∪ f j = (f i \ f j) ∪ f j := by ext; simp
  rw [he']
  unfold absent
  rw [Profile.missing (subset_univ _),hu,sum_union sdiff_disjoint]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (by linarith [hs i j he,hf j]) ht))

theorem varying_events [Fintype V] (hw : ∀ v, 0 ≤ w v) (ht : 0 ≤ t)
    (f : Fin n → Finset V) (hc : ∀ i, Hits (singles (f i)) H)
    (hf : ∀ i, T ≤ ∑ v ∈ f i, w v)
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ v ∈ f i \ f j, w v) :
    (∑ i, exp (-(t*∑ v ∈ f i, w v))) ≤ survive H univ w t + (n:ℝ)^2 * exp (-(t*(T+1/4))) := by
  have hm (i) : mean univ w t (absent (f i)) = exp (-(t*∑ v ∈ f i, w v)) := by
    unfold absent
    rw [Profile.missing (subset_univ _)]
  have h₁ := Profile.monotone (W:=univ) ht (fun v _ => hw v)
    (fun X _ => excess f hc X)
  rw [sum_mean _ _ _ (fun i => absent (f i)),add_mean,
    sum_mean _ _ _ (fun i X => ∑ j, overlap f i j X)] at h₁
  simp_rw [hm,sum_mean _ _ _ (overlap f _)] at h₁
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => overlap_bound f hf hs ht i j
  have h₃ := h₁.trans (add_le_add le_rfl h₂)
  simpa only [survive,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc] using h₃

theorem two_events [Fintype V] (hw : ∀ v, 0 ≤ w v) (ht : 0 ≤ t)
    (f : Fin n → Finset V) (hc : ∀ i, Hits (singles (f i)) H)
    (hf : ∀ i, (∑ v ∈ f i, w v) = T)
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ v ∈ f i \ f j, w v) :
    n * exp (-(t*T)) ≤ survive H univ w t + (n:ℝ)^2 * exp (-(t*(T+1/4))) := by
  have h := varying_events hw ht f hc (fun i => (hf i).ge) hs
  simpa only [hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem column_lower {u : Row n → ℝ} (hw : ∀ v, 0 ≤ u v) (ht : 0 ≤ t)
    (hf : ∀ i, (∑ D ∈ column i, u D) = T)
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D)
    (hm : m ≤ n) (r : ℕ) :
    (m:ℝ) ≤ exp (t*T) * survive (model r n) univ u t + (m:ℝ)^2 * exp (-(t/4)) := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm,Fin.castLE_injective hm⟩
  have h₁ := two_events hw ht (fun i => column (e i)) (fun i => column_hits r _)
    (fun i => hf _) (fun i j hij => hs _ _ (e.injective.ne hij))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos (t*T)).le
  have h₃ : exp (t*T) * exp (-(t*(T+1/4))) = exp (-(t/4)) := by
    rw [←exp_add]; congr 1; ring
  have h₄ : exp (t*T) * exp (-(t*T)) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  linarith [congrArg ((m:ℝ) * ·) h₄,congrArg ((m:ℝ)^2 * ·) h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum
