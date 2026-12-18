import DyadSampling
import ConfidencePair

/-!
# Tensoring Bernoulli instances with the same intensities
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

theorem bernoulli_law (hp : p < 1) (W : Finset V) (f : Finset V → ℝ) :
    coin W p f = law W (-log (1-p)) f := by
  have hc : chance (-log (1-p)) = p := by
    rw [chance,neg_neg,exp_log (sub_pos.mpr hp)]
    ring
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin,law,op]
  | @insert v W hv ih => rw [coin_insert hv,law_insert hv,hc,ih,ih]

omit [DecidableEq V] in
theorem transfer (hp : p < 1) (W : Finset V) (H : Graph V) :
    coin W p (okay H) = survive H W (fun _ => 1) (-log (1-p)) := by
  classical
  rw [bernoulli_law hp,survive,Profile.constant_weight,mul_one]

def inject (n : ℕ) : ℕ ↪ ℕ :=
  ⟨Nat.pair n, fun _ _ h => (Nat.pair_eq_pair.mp h).2⟩

theorem join {H G : Graph ℕ} {W U : Finset ℕ}
    (hp : p < 1) (hq : 0 < q) (hr : ranked H W k) (hr' : ranked G U k)
    (hc : Costly H (fun _ => q) a) (hc' : Costly G (fun _ => q) b) :
    ∃ (D : Finset ℕ) (K : Graph ℕ), ranked K D k ∧ Costly K (fun _ => q) (a+b) ∧
      coin D p (okay K) = coin W p (okay H) * coin U p (okay G) := by
  let e := inject 0
  let f := inject 1
  have hd : Disjoint (W.map e) (U.map f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    obtain ⟨y,_,hy⟩ := mem_map.mp hy
    have : (1:ℕ) = 0 := (Nat.pair_eq_pair.mp (show Nat.pair 1 y = Nat.pair 0 v from hy)).1
    contradiction
  have h₀ : ∀ v : ℕ, 0 < (fun _ => q) v := fun _ => hq
  have hn := rename_rank hr e
  have hm := rename_rank hr' f
  have he : ∀ _ : ℕ, q=q := fun _ => rfl
  refine ⟨_,_,disjoint_rank hn hm,
    disjoint_cost hn.base hm.base hd (rename_cost hc (e:=e) he h₀ hr.base)
      (rename_cost hc' (e:=f) he h₀ hr'.base) h₀,?_⟩
  have hi : ∀ _ : ℕ, (1:ℝ)=1 := fun _ => rfl
  rw [transfer hp,transfer hp W,transfer hp U,disjoint_law hn.base hm.base hd,
    rename_probability (w:=fun _ => 1) e hi,rename_probability (w:=fun _ => 1) f hi]

end
end Flagship.Containers.Routing.Precision.Dyad
