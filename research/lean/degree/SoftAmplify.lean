import SoftStart

/-!
# Ensuring high density without increasing the rank bound
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

open Cross.Dense

theorem dense_system (hq : 0 < q) (hu : q ≤ 1) (hd : 1/q ≤ tower d) (n : ℕ) :
    ∃ (m : ℕ) (H : Graph (Fin m)), 0 < m ∧ Twin H ∧
      Resistant H q (cap (n+1)) (n+1) (q*m) ∧
      HalfWitness H univ q (cap (n+1)) (n+1) ∧
      (∀ E ∈ H, E.card ≤ tower (n+height (n+1)+d+10)) := by
  obtain ⟨V,dV,f,H,hw,hv⟩ := controlled hq hu hd n
  obtain ⟨E,he⟩ := hw.1
  have h : 2 ≤ Fintype.card V :=
    (le_trans (by decide : 2 ≤ 9) (hw.2.1.size E he)).trans (card_le_univ _)
  obtain ⟨l,hl⟩ := exists_nat_gt (q/q^Fintype.card V)
  have hl' : 0 < l := by
    have : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl.le
    exact_mod_cast this
  obtain ⟨hm,K,hk⟩ := boards h ((2*(n+1)^2+1)*l)
  have : Nonempty (Fin (Cross.Dense.size (Fintype.card V) ((2*(n+1)^2+1)*l))) := ⟨⟨0,hm⟩⟩
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := place_all hw hq hu (cap_nn _) hk hl'
    ((div_le_iff₀ (by positivity)).mp hl.le)
  rw [Fintype.card_fin] at h₂
  exact ⟨_,B,hm,h₁,h₂,h₃,fun _ he => (h₄ _ he).trans hv⟩

end
end Flagship.Containers.Routing.Soft.Families
