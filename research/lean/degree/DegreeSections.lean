import DegreeBound
import DecisionLength

/-!
# The degree of the minimal family cannot increase under forcing and restriction
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

theorem Bounded.section (hd : Bounded (trim H) d) (S W : Finset V) :
    Bounded (trim (residual H S W)) d := by
  intro v
  let A := (trim H).filter fun E => v ∈ E
  have hs : (trim (residual H S W)).filter (fun E => v ∈ E) ⊆
      A.image (fun E => E \ S) := by
    intro E he
    obtain ⟨ht,hv⟩ := mem_filter.mp he
    obtain ⟨F,hf,rfl⟩ := mem_image.mp (trim_subset _ ht)
    obtain ⟨hF,hh⟩ := mem_filter.mp hf
    obtain ⟨G,hg,hGF⟩ := trim_cover H F hF
    have hm : G \ S ∈ residual H S W :=
      mem_image_of_mem (fun J => J \ S) (show G ∈ induced H (S ∪ W) from
        mem_filter.mpr ⟨trim_subset H hg,hGF.trans hh⟩)
    have heq := (mem_filter.mp ht).2 _ hm (sdiff_subset_sdiff hGF Subset.rfl)
    rw [←heq] at hv
    exact mem_image.mpr ⟨G,mem_filter.mpr ⟨hg,(mem_sdiff.mp hv).1⟩,heq⟩
  exact (card_le_card hs).trans (card_image_le.trans (hd v))

omit [DecidableEq V] in
theorem rank (H : Graph V) : ∀ E ∈ H, E.card ≤ H.sup Finset.card :=
  fun _ he => le_sup (f:=Finset.card) he

theorem local_maps (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (ha : 4*(m:ℝ)*q ≤ 1) (hδ : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (4*m*q) 4 := by
  have hp : 0 < 4*(m:ℝ)*q := by positivity
  refine Decision.from_sections hp hq.le (by norm_num) hδ ?_ (rank H)
  intro S B _ _ hs hl
  have hb : Based (residual H S B) B := ranked.base (r:=H.sup Finset.card) (residual_ok hs (rank H))
  rw [odds_one,Real.log_exp] at hl
  obtain ⟨G,hg,h⟩ := minimal hb hm (hd.section S B) hq le_rfl ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hp⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*q by positivity)).trans_eq (by ring))

theorem maps (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < 4) (W : Finset V) :
    Maps H W q δ (16*m) := by
  rw [show (16:ℝ)*m = 4*(4*(m:ℝ)) by ring]
  rcases le_or_gt (4*(m:ℝ)*q) 1 with ha | ha
  · exact (local_maps hm hd hq ha hδ' W).maps (by positivity) hq hδ hδ'
  · exact trivial_maps hq.le hδ (by linarith) H W

end
end Flagship.Containers.Routing.Degree
