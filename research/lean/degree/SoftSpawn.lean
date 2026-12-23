import SoftRoom
import SoftCopy

/-!
# A recursive construction with a controlled vertex count
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem rare_system (hq : 0 < q) (hu : q ≤ 1) (hb : 0 ≤ b)
    (hw : 1/q ≤ z) (hn : n+1 ≤ z) (ht : b*(3/q^2)^n ≤ z)
    (h₀ : gauge z 9 ≤ tower h) :
    ∃ (V : Type) (_d : DecidableEq V) (_f : Fintype V) (H : Graph V),
      Witness H q b (n+1) ∧ gauge z (Fintype.card V) ≤ tower (h+n) := by
  induction n generalizing b with
  | zero =>
    let E := (univ : Finset (Fin 9))
    have hT : Twin ({E} : Graph (Fin 9)) := by
      constructor <;> simp [E]
    refine ⟨Fin 9,inferInstance,inferInstance,{E},
      ⟨singleton_nonempty _,hT,point (mem_singleton_self _),rare_one _ _ hb⟩,?_⟩
    rwa [Fintype.card_fin,Nat.add_zero]
  | succ n ih =>
    have hc : b*(1+↑(2:ℕ))/q^2*(3/q^2)^n ≤ z := by
      rw [pow_succ] at ht
      exact (show _ = b*((3/q^2)^n*(3/q^2)) by push_cast;ring).trans_le ht
    obtain ⟨V,d,f,H,⟨_,hh,μ,hr⟩,hs⟩ := ih (by positivity) (by omega) hc
    let l := room z (Fintype.card V)
    have hl := (room_bounds z (Fintype.card V) l rfl).1
    have hz : b ≤ z := by
      refine le_trans ?_ ht
      exact le_mul_of_one_le_right hb (one_le_pow₀ ((one_le_div (by positivity)).mpr
        ((pow_le_one₀ hq.le hu).trans (by norm_num))))
    have ha : ample V q b (n+1) l := fits _ hq hb hw (by omega) hz
    have hl' : 9 ≤ l := by omega
    refine ⟨Site V l,inferInstance,inferInstance,array H l,
      ⟨insert_nonempty ..,array_twin hh hl',_,rare_step hh hq hu hb hl' ha hr⟩,?_⟩
    rw [card_site,←Nat.add_assoc,level]
    exact (step_space (k:=Fintype.card V) (z:=z) (l:=l) rfl le_rfl).trans
      (Nat.pow_le_pow_right (by decide) hs)

end
end Flagship.Containers.Routing.Soft.Families
