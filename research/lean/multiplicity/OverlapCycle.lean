import OverlapConvert

/-!
# Balanced cyclic pairs already suffice up to the critical fraction
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

theorem rotate_ne (hb : 2 ≤ b) (a : Fin b) : a ≠ finRotate b a := by
  intro h
  cases b with
  | zero => omega
  | succ n =>
    have hn := congrArg Fin.val h
    rw [finRotate_apply, Fin.val_add_one] at hn
    split at hn
    next he => rw [he,Fin.val_last] at hn; omega
    omega

def cycle (hb : 2 ≤ b) : Palette b b where
  left := id
  right := finRotate b
  diff := rotate_ne hb

theorem twice (hb : 2 ≤ b) (a : Fin b) :
    (univ.filter fun i => (cycle hb).meets i a).card = 2 := by
  let e := finRotate b
  have hx : a ≠ e.symm a := by
    intro h
    exact rotate_ne hb a ((e.apply_symm_apply a).symm.trans (congrArg e h.symm))
  have hh : (univ.filter fun i => (cycle hb).meets i a) = {a,e.symm a} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    change a = i ∨ a = e i ↔ _
    rw [←e.symm_apply_eq]
    grind
  rw [hh,card_pair hx]

theorem balanced (hb : 2 ≤ b) (z : Word t b) :
    ∑ i : Fin b, (cycle hb).score (fun _ => i) z = t*2 := by
  have eq (i : Fin b) : (cycle hb).score (fun _ => i) z =
      ∑ u, if (cycle hb).meets i (z u) then (1:ℕ) else 0 := by
    simp [Palette.score]
  simp_rw [eq]
  rw [sum_comm]
  simp [twice]

theorem low_saving (hb : 2 ≤ b) (hs : s*b ≤ 2*t) :
    ∃ n, ∃ C : Fin n → CNF (t*b), Scheme C s ∧ Bounded C b := by
  have hn : (cycle hb).Net s (t:=t) (fun i : Fin b => fun _ => i) := by
    intro z
    by_contra! h
    have : NeZero b := ⟨by omega⟩
    have hh := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => h i)
    rw [balanced hb] at hh
    simp at hh
    rw [mul_comm s b] at hs
    omega
  exact hn.scheme (by omega)

end
end Flagship.Binary.Multiplicity
