import ResponseOrder

/-!
# Greedy maximizes the retained weight on every activated set
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {ι : Type*} {L : ι → Finset V} {D : Finset ι} {σ : Finset ι → Prop}
  {Q : ι → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {α : Type*} {f g : Finset V → ℝ} {A : Finset V → α}

variable {o : V → ℕ} {w : V → ℝ}

theorem erase_drop (A : Finset V) (w : V → ℝ) (v : V) :
    ∑ i ∈ A.erase v, (w i - w v) = ∑ i ∈ A, w i - (A.card : ℝ)*w v := by
  have hh : ∑ i ∈ A.erase v, (w i - w v) = ∑ i ∈ A, (w i - w v) := by
    by_cases he : v ∈ A
    · rw [sum_erase_eq_sub he,sub_self,sub_zero]
    · rw [erase_eq_of_notMem he]
  rw [hh,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem max_kept (h : ExchangeOn P C) (ho : RanksBy C w o) (hx : X ⊆ C)
    (hi : I ⊆ X) (hl : P I) (hw : ∀ i ∈ X, 0 ≤ w i) :
    ∑ i ∈ I, w i ≤ ∑ i ∈ kept P o X, w i := by
  induction X using Finset.strongInductionOn generalizing I w with
  | _ X ih =>
    rcases eq_empty_or_nonempty X with rfl | hn
    · have hI := subset_empty.mp hi
      simp only [hI,subset_empty.mp (kept_subset P o ∅),sum_empty,le_refl]
    obtain ⟨v,hv,hm⟩ := exists_max_image X o hn
    have hh : RanksBy C (fun i => w i - w v) o :=
      fun i hi j hj h' => sub_le_sub (ho i hi j hj h') le_rfl
    have h' := ih _ (erase_ssubset hv) hh ((erase_subset _ _).trans hx)
        (erase_subset_erase v hi) (h.down (erase_subset v I) (hi.trans hx) hl)
        (fun i h' => sub_nonneg.mpr
          (ho i (hx (mem_erase.mp h').2) v (hx hv) (hm i (mem_erase.mp h').2)))
    rw [keep_erase hm,erase_drop,erase_drop] at h'
    have hle : I.card ≤ (kept P o X).card := by
      have h₂ := exchange_count h o hx hi hl
      rw [kept,card_sdiff_of_subset (show rejected P o X ⊆ X from filter_subset _ _)]
      omega
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (hw _ hv)
    linarith

theorem max_rises (h : ExchangeOn P C) (hf : Injective o)
    (ho : RanksBy C w o) (hw : ∀ i ∈ C, 0 ≤ w i)
    (hy : Y ⊆ C) (hs : X ⊆ Y) :
    ∑ i ∈ kept P o X, w i ≤ ∑ i ∈ kept P o Y, w i :=
  max_kept h ho hy ((kept_subset P o X).trans hs) (kept_legal h hf _)
    (fun i hi => hw i (hy hi))


end
end Flagship.Containers.Routing
