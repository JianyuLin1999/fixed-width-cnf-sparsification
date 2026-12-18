import DyadUnion
import PeakSupremum

/-!
# Attaching a fixed number of independent copies
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem attach {H G : Graph ℕ} {W U : Finset ℕ}
    (hp : p < 1) (hq : 0 < q) (hr : ranked H W k) (hr' : ranked G U k)
    (hc : Costly H (fun _ => q) 1) (hc' : Costly G (fun _ => q) x) (m : ℕ) :
    ∃ (D : Finset ℕ) (K : Graph ℕ), ranked K D k ∧ Costly K (fun _ => q) (m+x) ∧
      coin D p (okay K) = coin W p (okay H)^m * coin U p (okay G) := by
  induction m with
  | zero => exact ⟨U,G,hr',by simpa,by simp⟩
  | succ m ih =>
    obtain ⟨D,K,hK,ha,hb⟩ := ih
    obtain ⟨D',K',hK',hl,hu⟩ := join hp hq hK hr ha hc
    refine ⟨D',K',hK',?_,?_⟩
    · rw [Nat.cast_succ,add_right_comm]
      exact hl
    rw [hu,hb,pow_succ]
    ring

theorem outcome_of {H : Graph ℕ} {W : Finset ℕ}
    (hp : p < 1) (hp' : 0 ≤ p) (hq : 0 < q) (he : p/q=t)
    (hr : ranked H W k) (hc : Costly H (fun _ => q) b) (ha : a < b)
    (strict : Bool) : coin W p (okay H) ∈ outcomes k a t strict := by
  have hh (G : Graph ℕ) (hg : Covers G H) : a < ∑ F ∈ G, q^F.card := by
    simpa only [Fragments.price,prod_const] using ha.trans_le (hc G (to_hits hg))
  exact ⟨W,H,p,q,hq,hp',hp.le,he,hr,fun G h => (hh G h).le,fun _ => hh,rfl⟩

theorem bounded (k : ℕ) (T t : ℝ) (strict : Bool) :
    BddAbove (outcomes k T t strict) := by
  refine ⟨1,fun x hx => ?_⟩
  obtain ⟨W,H,p,q,hq,hp,hp',_,hr,_,_,rfl⟩ := hx
  refine (ordinary hq hp hp' H W).trans ?_
  have ha := (Profile.safe hr.base (div_nonneg hp hq.le) (w:=fun _ => q) (fun _ _ => hq))
  exact (log_nonpos_iff ha.1.le).mp (neg_nonneg.mp ha.2)

end
end Flagship.Containers.Routing.Precision.Dyad
