import SoftResidual
import SoftAmplify

/-!
# Fixed density and arbitrary cost for fractional combinations of passing parts
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- A large remainder persists even if rates and prices differ between parts. -/
theorem separation (hq : 0 < q) (hu : q ≤ 1) (hd : 1/q ≤ tower d) (n : ℕ) :
    ∃ (m : ℕ) (H : Graph (Fin m)), 0 < m ∧ Twin H ∧ trim H = H ∧
      (∀ P : Finset (Fin m), 2 ≤ P.card → (above H P).card ≤ 2) ∧
      (∀ E ∈ H, E.card ≤ tower (n+height (n+1)+d+10)) ∧ Heavy q (q*m/2) H ∧ Hard H univ q (n+1) ∧
      (∀ p : ℝ, 512*q ≤ p → p ≤ 1 → coin univ p (okay H) ≤ Real.exp (-(p*m/8))) ∧
      Maps H univ q (1/8) 2048 := by
  obtain ⟨m,H,hm,ht,hr,_,hlen⟩ := dense_system hq hu hd n
  have hb : Based H univ :=
    fun E he => ⟨card_pos.mp (lt_of_lt_of_le (by decide) (ht.size E he)),subset_univ _⟩
  have hH := hr.heavy (by positivity)
  have hp := (ht.sub (trim_subset _)).pairs
  refine ⟨m,H,hm,ht,ht.trim,fun _ h => ht.small h,hlen,hH,?_,?_,?_⟩
  · intro J I o hv hd
    refine residual_price hb ht hq (Nat.succ_pos n) ?_ hv hd
    rwa [card_univ,Fintype.card_fin]
  · intro p h h'
    have hx := avoidance hb (by decide : 0 < 2) hp hq
      (a:=p) (by push_cast;linarith) h' hH
    rwa [show p * (q*m/2) / (4*q) = p*m/8 by field_simp;ring] at hx
  · have h := fingerprints (by decide : 0 < 2) hp hq
      (by norm_num : (0:ℝ) < 1/8) (by norm_num) univ
    norm_num at h
    exact h

end
end Flagship.Containers.Routing.Soft.Families
