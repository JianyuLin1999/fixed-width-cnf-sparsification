import SpectrumPositive

/-!
# Realizing every feasible table by a single positive weighted hypergraph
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

theorem trimmed_injective {u : Row n → ℝ} (hw : ∀ D, 0 ≤ u D)
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D) :
    Injective (fun i => column i ∩ support univ u) := by
  let S := support univ u
  let f (i : Fin n) := column i ∩ S
  intro i j he
  change f i = f j at he
  by_contra hij
  have hz : (column i \ column j) ∩ S = ∅ := by
    ext D
    simp only [notMem_empty,iff_false,mem_inter,mem_sdiff]
    rintro ⟨⟨hi,hj⟩,hs⟩
    have h₁ : D ∈ f j := he ▸ (show D ∈ f i from mem_inter.mpr ⟨hi,hs⟩)
    exact hj (mem_inter.mp h₁).1
  have h := hs i j hij
  rw [←support_mass hw (subset_univ _),hz,sum_empty] at h
  norm_num at h

theorem one_system (hn : Feasible r T n) :
    ∃ (W : Finset (Row n)) (H : Graph (Row n)) (w : Row n → ℝ)
      (f : Fin n → Finset (Row n)),
      (∀ v, 0 < w v) ∧ ranked H W r ∧ Costly H w T ∧ Injective f ∧
      ∀ i, Pure H W w T (f i) := by
  obtain ⟨u,hw,hf,hs,hc⟩ := hn
  let S := support univ u
  let f (i : Fin n) := column i ∩ S
  have hi : Injective f := trimmed_injective hw hs
  exact ⟨S,induced (model r n) S,pad u,f,pad_pos _,Half.rank_inside (model_rank r n) _,
    remove_zero hw (model_rank r n).base hc,hi,
    fun i => trim hw ⟨subset_univ _,hf i,column_hits r i⟩⟩

theorem truncate (hn : Feasible r T n) (hm : m+1 ≤ n) : Feasible r T (m+1) := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system hn
  exact of_family hw hr hc (hi.comp (Fin.castLE_injective hm))
    (fun i => hp (Fin.castLE hm i))

theorem criterion (hr : 1 ≤ r) (hT : 0 ≤ T) :
    n+1 ≤ index r T ↔ Feasible r T (n+1) :=
  ⟨truncate (realize hr hT),le_index hT⟩

theorem contains (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    {f : Fin n → Finset V} (hi : Injective f) (hp : ∀ i, Pure H W w T (f i)) :
    n ≤ index r T := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hT : 0 ≤ T := (hp 0).2.1 ▸ (show 0 ≤ ∑ v ∈ f 0, w v from
      sum_nonneg (fun v _ => (hw v).le))
    exact le_index hT (of_family hw hr hc hi hp)

end
end Flagship.Containers.Routing.Precision.Spectrum
