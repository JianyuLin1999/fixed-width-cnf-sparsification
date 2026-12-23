import PairParts

/-!
# Disjoint complete bipartite graphs of prescribed sizes
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

theorem box (hq : 0 < q) (hp : p < 1) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hj : x ≤ j*q) (hn : 1 ≤ n*q) (W : Finset ℕ) :
    ∃ (U : Finset ℕ) (G : Graph ℕ), Disjoint W U ∧ Bip G U ∧
      Costly G (fun _ => q) x ∧ coin U p (okay G) = 1-(1-(1-p)^j)*(1-(1-p)^n) := by
  obtain ⟨L,hl,cl⟩ := fresh W j
  obtain ⟨R,hr,cr⟩ := fresh (W ∪ L) n
  obtain ⟨hr,hd⟩ := disjoint_union_left.mp hr
  have ha := sites_rank L
  have hb := sites_rank R
  have wa : Cert (singles L) L (fun _ => q) x :=
    sites_cert (fun _ => hq) hx hu (by simpa [cl])
  have wb : Cert (singles R) R (fun _ => q) 1 :=
    sites_cert (fun _ => hq) zero_le_one le_rfl (by simpa [cr])
  have hc := joined_cert hd ha hb (fun _ => hq) wa wb zero_le_one
  rw [mul_one] at hc
  refine ⟨L ∪ R,_,disjoint_union_right.mpr ⟨hl,hr⟩,complete hd,?_,?_⟩
  · exact lower (fun _ => hq) (fun _ => affordable (joined_rank hd ha hb) hc)
  rw [←time_coin hp]
  have he := occurs hd ha hb (fun _ => 1) (-log (1-p))
  simp only [all_single,sum_const,nsmul_eq_mul,cl,cr,mul_one,neg_mul,neg_neg,
    mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hp)] at he
  linarith

theorem copies (hq : 0 < q) (hp : p < 1) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hj : x ≤ j*q) (hn : 1 ≤ n*q) (m : ℕ) :
    ∃ (U : Finset ℕ) (G : Graph ℕ), Bip G U ∧ Costly G (fun _ => q) (m+x) ∧
      coin U p (okay G) =
        (1-(1-(1-p)^n)^2)^m * (1-(1-(1-p)^j)*(1-(1-p)^n)) := by
  induction m with
  | zero =>
    obtain ⟨U,G,_,h,hc,he⟩ := box hq hp hx hu hj hn ∅
    exact ⟨U,G,h,by simpa,by simpa⟩
  | succ m ih =>
    obtain ⟨W,H,h,hc,he⟩ := ih
    obtain ⟨U,G,hd,h',hc',he'⟩ := box hq hp zero_le_one le_rfl hn hn W
    refine ⟨W ∪ U,H ∪ G,h.join h' hd,?_,?_⟩
    · rw [Nat.cast_succ,add_right_comm]
      exact disjoint_cost h.base h'.base hd hc hc' (fun _ => hq)
    rw [←time_coin hp,disjoint_law h.base h'.base hd,time_coin hp,time_coin hp,
      he,he',pow_succ]
    ring

end
end Flagship.Containers.Routing.Pair
