import SpectrumModel

/-!
# A uniform gap from an infeasible finite system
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

open Filter Topology

theorem closed_limit {u : ℕ → Row n → ℝ} {a : Row n → ℝ} {d : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ k, Relaxed r T (d k) n (u k)) : Fits r T n a := by
  have h₁ (S : Finset (Row n)) : Tendsto (fun k => ∑ D ∈ S, u k D) atTop
      (𝓝 (∑ D ∈ S, a D)) :=
    tendsto_finsetSum _ (fun D _ => tendsto_pi_nhds.mp hu D)
  refine ⟨fun D => ge_of_tendsto (tendsto_pi_nhds.mp hu D)
    (Eventually.of_forall fun k => ((h k).1 D).1),?_,?_,?_⟩
  · intro i
    apply le_antisymm
    · have H := le_of_tendsto_of_tendsto (h₁ (column i)) ((tendsto_const_nhds (x:=T)).add hd)
        (Eventually.of_forall fun k => ((h k).2.1 i).2)
      simpa using H
    have H := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=T)).sub hd) (h₁ (column i))
      (Eventually.of_forall fun k => ((h k).2.1 i).1)
    simpa using H
  · intro i j hij
    exact ge_of_tendsto (h₁ _) (Eventually.of_forall fun k => (h k).2.2.1 i j hij)
  intro J hj
  have hp : Tendsto (fun k => Fragments.price (u k) J) atTop (𝓝 (Fragments.price a J)) :=
    tendsto_finsetSum _ (fun F _ => tendsto_finsetProd _ fun D _ => tendsto_pi_nhds.mp hu D)
  have he := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=T)).sub ((hd.const_mul 2).const_mul (n:ℝ))) hp
    (Eventually.of_forall fun k => (h k).2.2.2 J hj)
  simpa using he

theorem stable (r n : ℕ) (T : ℝ) (P : (Row n → ℝ) → Prop)
    (hp : ∀ (u : ℕ → Row n → ℝ) a, Tendsto u atTop (𝓝 a) → Fits r T n a →
      ∀ᶠ k in atTop, P (u k)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ u, Relaxed r T δ n u → P u := by
  by_contra! hh
  let d (k : ℕ) : ℝ := 1 / ((k:ℝ)+1) / 8
  have hd (k) : 0 < d k := by unfold d; positivity
  have hd' (k) : d k ≤ 1/8 := by
    exact div_le_div_of_nonneg_right (div_le_self (by norm_num) (by simp)) (by norm_num)
  choose u hu using fun k => hh (d k) (hd k) (hd' k)
  have hx (k) : u k ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => T+1) :=
    ⟨fun D => ((hu k).1.1 D).1,fun D => ((hu k).1.1 D).2⟩
  obtain ⟨a,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  have h₀ : Tendsto d atTop (𝓝 0) := by
    simpa [d] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 8)
  have hf := closed_limit ht (h₀.comp hφ.tendsto_atTop) (fun k => (hu (φ k)).1)
  obtain ⟨k,hk⟩ := (hp _ a ht hf).exists
  exact (hu (φ k)).2 hk

theorem gap (r n : ℕ) (T : ℝ) (hn : ¬ Feasible r T n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ u, ¬ Relaxed r T δ n u := by
  exact stable r n T (fun _ => False) (fun _ a _ h => (hn ⟨a,h⟩).elim)

end
end Flagship.Containers.Routing.Precision.Spectrum
