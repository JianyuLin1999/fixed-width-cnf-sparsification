import SpectrumDeficit
import SpectrumFill
import SpectrumRight

/-!
# The deficit is zero precisely at the attainable indices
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

theorem next_price (hr : 1 ≤ r) (hT : 0 ≤ T) (hj : 1 ≤ j) (hk : j ≤ k)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hn : j ≤ index r (T+δ)) :
    δ ∈ tolerances r k T j := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨W,H,w,f,hw,hH,hc,hi,hp⟩ :=
      one_system ((criterion hr (by positivity)).mp hn)
    have h₀ : Costly H w (T-0) := fun G hg => by linarith [hc G hg]
    have h₁ := fill_panel (f:=f) (δ:=δ) hw hH hr h₀ (fun i => (hp i).2.2)
      (fun i a h => le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
        ((hp i).distance (hp a) hc hw (hi.ne h)))
      (fun i => (hp i).2.1.le) (le_refl 0) hT hd (by linarith)
    refine mem_tolerances.mpr ⟨j+1,⟨hj,hk⟩,univ,by simp,⟨hd,hd'⟩,_,h₁,?_⟩
    intro i _
    rw [common_column,column_sum,add_zero]
    exact (hp i).2.1.le

theorem full_columns (h : 0 ∈ tolerances r k T j) : j ≤ index r T := by
  obtain ⟨n,_,A,hA,_,u,hu,he⟩ := mem_tolerances.mp h
  let e := A.equivFin.symm
  let f (i : Fin A.card) := column (e i).val ∩ support univ u
  have hw := fun D => (hu.1 D).1
  have hi : Injective f := fun _ _ hh => e.injective
    (Subtype.ext (trimmed_injective hw hu.2.1 hh))
  have hh (i : Fin A.card) : Pure (model r n) univ u T (column (e i).val) := by
    exact ⟨subset_univ _,le_antisymm (by simpa using he _ (e i).property)
      (hu.column _),column_hits r _⟩
  exact hA.trans (contains (pad_pos u) (Half.rank_inside (model_rank r n) _)
    (remove_zero hw (model_rank r n).base hu.2.2) hi (fun i => trim hw (hh i)))

theorem deficit_bounds (h : δ ∈ tolerances r k T j) : 0 ≤ deficit r k T j ∧
    deficit r k T j ≤ δ := by
  obtain ⟨_,_,_,_,h₁,_⟩ := mem_tolerances.mp (deficit_mem ⟨δ,h⟩)
  exact ⟨h₁.1,deficit_le h⟩

theorem deficit_zero (hr : 1 ≤ r) (hT : 0 ≤ T) (hj : 1 ≤ j) (hk : j ≤ k)
    (hd : (tolerances r k T j).Nonempty) :
    deficit r k T j = 0 ↔ j ≤ index r T := by
  constructor
  · intro hh
    exact full_columns (k:=k) (hh ▸ deficit_mem hd)
  intro hn
  have h := next_price hr hT hj hk (le_refl 0) zero_le_one (by simpa)
  exact le_antisymm (deficit_bounds h).2 (deficit_bounds h).1

end
end Flagship.Containers.Routing.Precision.Spectrum
