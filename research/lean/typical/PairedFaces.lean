import CheapestShadow

/-!
# The cost of two punctured edges, including arbitrary overlap
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def closeFace (z : Token n) := insert z.2 z.1
def doubleFace (p : Token n × Token n) := p.1.1 ∪ p.2.1

theorem token_sum (hf : Ranked h F) (hs : G ⊆ F)
    (f : Point n → ℝ) (hp : ∀ E, 0 ≤ f E) :
    (∑ z ∈ tokens G, f (closeFace z)) ≤ h*∑ E ∈ F, f E := by
  let g : Token n → Token n := fun z => ⟨closeFace z,z.2⟩
  have he : (tokens G).image g ⊆ (F.sigma (fun E => E) : Finset (Token n)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨hs (mem_token.mp hx).2,mem_insert_self _ _⟩
  have hinj : Set.InjOn g ↑(tokens G) := by
    let f' : Token n → Token n := fun z => ⟨z.1.erase z.2,z.2⟩
    have hi (z : Token n) (hz : z ∈ tokens G) : f' (g z) = z := by
      simp only [f',g,closeFace,erase_insert (mem_token.mp hz).1]
    intro x hx y hy hxy
    exact (hi x hx).symm.trans ((congrArg f' hxy).trans (hi y hy))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun z : Token n => f z.1) he
    (fun _ _ _ => hp _)
  rw [sum_image hinj,sum_sigma] at hh
  refine hh.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun E hE => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf E hE).2) (hp _)

theorem single_payment (hf : Ranked h F) (hs : G ⊆ F) (hq : 0 ≤ q) :
    q*(∑ z ∈ tokens G, q^z.1.card) ≤ h*mass q F := by
  rw [mul_sum]
  refine le_trans ?_ (token_sum hf hs (fun E => q^E.card) (fun _ => by positivity))
  exact sum_le_sum fun z hz => le_of_eq (by rw [closeFace,
    card_insert_of_notMem (mem_token.mp hz).1,pow_succ'])

theorem double_entry (hq : 0 ≤ q) (hq' : q ≤ 1) (y z : Token n) :
    q^2 * q^(doubleFace (y,z)).card ≤ q^(closeFace y ∪ closeFace z).card := by
  rw [←pow_add,closeFace,closeFace,insert_union,union_insert,doubleFace]
  apply pow_le_pow_of_le_one hq hq'
  have h₁ := card_insert_le y.2 (insert z.2 (y.1 ∪ z.1))
  have h₂ := card_insert_le z.2 (y.1 ∪ z.1)
  dsimp only
  omega

theorem double_payment (hf : Ranked h F) (hs : G ⊆ F)
    (hc : Capped q F) (hq : 0 < q) (hq' : q ≤ 1) :
    q^2*(∑ p ∈ tokens G ×ˢ tokens G, q^(doubleFace p).card) ≤
      (h:ℝ)^2 * mass q F * (mass q F + 2^h) := by
  have hm := mass_nn hq.le F
  rw [sum_product,mul_sum]
  calc
    _ ≤ ∑ z ∈ tokens G, h * (q^(closeFace z).card * (mass q F + 2^h)) := by
      apply sum_le_sum
      intro z hz
      rw [mul_sum]
      apply (sum_le_sum (fun y _ => double_entry hq.le hq' z y)).trans
      apply (token_sum hf hs (fun E => q^(closeFace z ∪ E).card) (fun _ => by positivity)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (hc.row hq (closeFace z)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (pow_le_pow_right₀ (by norm_num) (hf _ (hs (mem_token.mp hz).2)).2) _) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,←sum_mul,sq,mul_assoc _ (h:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (token_sum hf hs (fun E => q^E.card) (fun _ => by positivity)) (by positivity)) (by positivity)

end
end Typical.Survival
