import HeredityBound

/-!
# Relative counting and the role of minimality
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a s δ b u c z M R : ℝ} {m k n r i h j d : ℕ}


theorem Controlled.relative (ht : 0 ≤ t) (hx : Legal H X)
    (hM : 1 ≤ M) (hk : 0 < k) (hR : 32*k*M ≤ R) (hc : Controlled H A W X t M k) :
    A.card*chance t^k ≤ R^k*D H W t X := by
  obtain ⟨hw,hu⟩ := damped_sum hk hM hR
  have hn : 0 < M := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < R := by nlinarith
  have he (F) (hf : F ∈ A) := by
    have hs : ∅ ⊂ F := empty_ssubset.mpr (card_pos.mp ((hc F hf).2.1.symm ▸ hk))
    have h₀ := (hc F hf).2.2 _ hs
    rw [union_empty] at h₀
    exact h₀
  refine (Reach.packing ht hx hw (fun F hf => ⟨(hc F hf).1,(hc F hf).2.1⟩)
    (fun F hf => (he F hf).2.2) ?_).trans ?_
  · intro F hf B hb
    refine le_trans (overlap (R:=R) (chance_nn ht)
      (fun E hh => (hc E hh).2.1.trans (hc F hf).2.1.symm) ?_ hb) ?_
    · intro S hs
      rw [(hc F hf).2.1]
      exact (hc.link S).packing ht hM ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le k S.card)) (by norm_num)) hn.le).trans hR)
    · rwa [(hc F hf).2.1]
  apply mul_le_mul_of_nonneg_right _ (D_nn ht hx W)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ R^k by positivity)]

theorem honest (he : E ∈ trim (rare H W X t c k))
    (hs : S ⊂ E) : c^S.card * Z H W t X ≤ Z H W t (X ∪ S) := by
  obtain ⟨hh,hb⟩ := mem_filter.mp he
  obtain ⟨hw,_,hk,⟨F,hF,hE⟩,_⟩ := mem_filter.mp hh
  rcases S.eq_empty_or_nonempty with hz|hn
  · simp [hz]
  by_contra! h
  exact (Finset.ssubset_iff_subset_ne.mp hs).2 (hb S (mem_filter.mpr
    ⟨mem_powerset.mpr (hs.1.trans (mem_powerset.mp hw)),hn,(card_le_card hs.1).trans hk,
    ⟨F,hF,hs.1.trans hE⟩,h⟩) hs.1)

theorem links (ht : 0 ≤ t) (hx : Legal H X) (hc : 0 < c) (hc' : c ≤ 1/8)
    (hM : D H W t X - k*Real.log c ≤ M) :
    Controlled H ((trim (rare H W X t c k)).filter fun E => E.card = i) W X t M i := by
  intro E he
  obtain ⟨he,hi⟩ := mem_filter.mp he
  obtain ⟨hw,_,hk,_,hu⟩ := mem_filter.mp (mem_filter.mp he).1
  refine ⟨mem_powerset.mp hw,hi,?_⟩
  intro U hs
  have hl := honest he hs
  have hz := Z_pos ht hx W
  have hb : 0 < c^U.card * Z H W t X := by positivity
  refine ⟨?_,?_,?_⟩
  · by_contra h
    rw [Z_zero h] at hl
    exact hb.not_ge hl
  · have h := Real.log_le_log hb hl
    rw [Real.log_mul (by positivity) hz.ne',Real.log_pow] at h
    have hc₀ := Real.log_nonpos hc.le (by linarith)
    have hu₀ : (U.card:ℝ) ≤ k := by exact_mod_cast (card_le_card hs.1).trans hk
    unfold D at *
    linarith [mul_le_mul_of_nonpos_right hu₀ hc₀]
  · have hs' := card_lt_card hs
    refine hu.le.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact (pow_le_pow_of_le_one hc.le (by linarith) hs').trans
      (by rw [pow_succ,mul_comm];gcongr)

end
end Flagship.Containers.Routing.Sprinkle.Heredity
