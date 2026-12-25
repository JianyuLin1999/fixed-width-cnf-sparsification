import JumpTails

/-!
# Price of the last class and control of the current discount
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {A : I → Finset V}

omit [DecidableEq I] in
theorem last_offer (hw : ∀ v, 0 < w v) (h : Light w L A ε) :
    Offer w (fun E => E.card < L.card ∧ allHit L A E) (1/4) := by
  classical
  let S := twice (L.biUnion A) A L
  have h₂ : 2 * mass w S ≤ L.card * ((L.card:ℝ)-1) * ε := by
    have h₃ (i j : I) (hne : i ≠ j) :
        mass w (((if i ∈ L then A i else ∅) ∩
          (if j ∈ L then A j else ∅))) ≤ ε := by
      by_cases hi : i ∈ L
      · by_cases hj : j ∈ L
        · simpa [hi,hj] using (h.thin _ hi _ hj hne).le
        simp [hj,mass,h.pos.le]
      simp [hi,mass,h.pos.le]
    have he : twice (L.biUnion A) (fun i => if i ∈ L then A i else ∅) L = S := by
      ext v
      unfold S twice
      simp only [mem_filter]
      constructor
      · rintro ⟨hm,i,hi,j,hj,hne,ha,hb⟩
        exact ⟨hm,i,hi,j,hj,hne,by simpa [hi] using ha,by simpa [hj] using hb⟩
      rintro ⟨hm,i,hi,j,hj,hne,ha,hb⟩
      exact ⟨hm,i,hi,j,hj,hne,by simpa [hi] using ha,by simpa [hj] using hb⟩
    rw [←he]
    exact double_bound hw _ _ _ h₃
  refine ⟨singles S,?_,?_⟩
  · rw [sites_price]
    change mass w S ≤ 1/4
    linarith only [h₂,h.small,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L.card) h.pos.le]
  rintro E ⟨hc,hp⟩
  have hx (i : ↥L) : ∃ v ∈ E, v ∈ A i := hp _ i.2
  choose z hz ha using hx
  have hn : Fintype.card ↥E < Fintype.card ↥L := by simpa using hc
  obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨z i,hz i⟩ : E)) hn
  have heq : z i = z j := congrArg Subtype.val hij
  have hh : z i ∈ S := twice_of (mem_biUnion.mpr ⟨_,i.2,ha i⟩)
    i.2 j.2 (fun h => hne (Subtype.ext h)) (ha i) (heq.symm ▸ ha j)
  exact ⟨{z i},mem_image_of_mem _ hh,singleton_subset_iff.mpr (hz i)⟩

omit [DecidableEq I] in
theorem rate_bounds (hw : ∀ v, 0 < w v) (h : Light w L A ε)
    (hs : R ⊆ L) (hb : ∀ i ∈ R, saving w (A i) ≤ b) :
    0 ≤ discountRate w A R ∧ discountRate w A R ≤ 1 ∧
    1 - R.card*b ≤ discountRate w A R ∧ 3/4 ≤ discountRate w A R := by
  let u (i) := 1 - saving w (A i)
  have hn (i) (_ : i ∈ R) : 0 ≤ u i := sub_nonneg.mpr
    (max_le zero_le_one (sub_le_self _ (mass_nn hw _)))
  have hu (i) (_ : i ∈ R) : u i ≤ 1 := sub_le_self _ (saving_nonneg _ _)
  have hl (c : ℝ) (hh : ∀ i ∈ R, saving w (A i) ≤ c) :
      1-R.card*c ≤ discountRate w A R := by
    refine le_trans ?_ (product_loss hn hu)
    have hp := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul] at hp
    simp only [sub_sub_cancel]
    linarith
  have he := hl ε fun i hi => max_le h.pos.le (by linarith only [h.large i (hs hi)])
  exact ⟨prod_nonneg hn,prod_le_one hn hu,hl _ hb,
    by linarith only [he,tiny h.pos.le (h.restrict hs).small]⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
