import ResponseProjection

/-!
# Choosing the order at one finite matroid gate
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

def RanksBy (D : Finset ι) (w : ι → ℝ) (o : ι → ℕ) :=
  ∀ i ∈ D, ∀ j ∈ D, o i ≤ o j → w j ≤ w i

omit [DecidableEq V] in
theorem choose_ranks (D : Finset ℕ) (w : ℕ → ℝ) :
    ∃ o : ℕ → ℕ, Injective o ∧ RanksBy D w o := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases eq_empty_or_nonempty D with rfl | hn
    · exact ⟨id,injective_id,by simp [RanksBy]⟩
    obtain ⟨x,hx,hm⟩ := exists_max_image D w hn
    obtain ⟨f,hf,hw⟩ := ih _ (erase_ssubset hx)
    refine ⟨fun i => if i = x then 0 else f i + 1,?_,?_⟩
    · intro i j hij
      dsimp only at hij
      split_ifs at hij with h h' <;> first | omega | exact hf (by omega)
    intro i hi j hj
    dsimp only
    split_ifs with h h' h''
    · simp [h,h']
    · intro _
      rw [h]
      exact hm _ hj
    · intro hh
      omega
    intro hh
    exact hw i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h'',hj⟩) (by omega)

variable {o : V → ℕ} {w : V → ℝ}

def kept (P : Finset V → Prop) (o : V → ℕ) (X : Finset V) := X \ rejected P o X

theorem kept_subset (P : Finset V → Prop) (o : V → ℕ) (X : Finset V) :
    kept P o X ⊆ X := sdiff_subset

theorem kept_legal (h : ExchangeOn P C) (ho : Injective o) (X : Finset V) :
    P (kept P o X) := by
  by_contra hn
  obtain ⟨v,hv⟩ := edge_witness h ho hn
  have hu := struck_mono hv (kept_subset P o X)
  exact (mem_sdiff.mp hv.1).2 (mem_filter.mpr ⟨hu.1,hu⟩)

theorem keep_all (h : ExchangeOn P C) (hx : X ⊆ C) (hp : P X) (o : V → ℕ) :
    kept P o X = X := by
  apply Subset.antisymm (kept_subset _ _ _)
  intro v hv
  refine mem_sdiff.mpr ⟨hv,fun he => ?_⟩
  obtain ⟨_,Y,hy,_,hn,_⟩ := (mem_filter.mp he).2
  exact hn (h.down (insert_subset hv hy) hx hp)

theorem keep_erase (h : ∀ w ∈ X, o w ≤ o v) (P : Finset V → Prop) :
    kept P o (X.erase v) = (kept P o X).erase v := by
  rw [kept,kept,reject_erase h]
  ext i
  simp only [mem_sdiff,mem_erase]
  tauto


end
end Flagship.Containers.Routing
