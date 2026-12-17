import ReuseLawOfExample

/-!
# Two explicit bounds that have the same leading threshold
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem no_conflict (d k : ℕ) {X : Finset (Node d × Fin k)}
    (h : ∀ w : Word d, ¬ sheet k {left w} ⊆ X) :
    Legal (base (arcs target) k) X := by
  intro E he hu
  obtain ⟨A,hA,rfl⟩ := mem_image.mp he
  obtain ⟨⟨⟨s,x⟩,i⟩,_,rfl⟩ := mem_image.mp hA
  cases s
  · apply h x
    intro v hv
    exact hu (mem_product.mpr ⟨mem_insert.mpr (Or.inl (mem_singleton.mp
      (mem_product.mp hv).1)),mem_univ _⟩)
  · apply h (target (true,x) i).2
    intro v hv
    exact hu (mem_product.mpr ⟨mem_insert.mpr (Or.inr (mem_singleton.mpr
      (mem_singleton.mp (mem_product.mp hv).1))),mem_univ _⟩)

theorem bounds (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) (ht : 0 ≤ t) :
    Real.exp (-(Fintype.card (Word d) * rateCurve k t)) ≤
      coin univ (chance (t/m)) (okay (test d k m)) ∧
    coin univ (chance (t/m)) (okay (test d k m)) ≤
      Real.exp (-(Fintype.card (Word d) * rateCurve (2*k) t)) := by
  let H := base (arcs (target (d:=d))) k
  have he : coin univ (chance (t/m)) (okay (test d k m)) = law univ t (okay H) := by
    rw [coin_intensity]
    have hh := real_law univ m (t/m) (okay H)
    rw [sheet,univ_product_univ,mul_div_cancel₀ t (by positivity : (m:ℝ) ≠ 0)] at hh
    rw [←hh]
    apply law_congr
    intro X _
    simp [test,family,H,okay,blow_legal X hm]
  let i : Fin d := ⟨0,hd⟩
  have hm₁ := rows_probability (fun x : Word d => sheet k {left x})
    (fun _ => subset_univ _) (fun _ => by simp [sheet]) hk
    (fun x y h => disjoint_left.mpr (by
      intro v hv hu
      exact h (congrArg Prod.snd ((mem_singleton.mp (mem_product.mp hv).1).symm.trans
        (mem_singleton.mp (mem_product.mp hu).1))))) ht univ
  have hm₂ := rows_probability (street k i) (fun _ => subset_univ _)
    (fun x => by simp [street,sheet,card_pair (no_fixed _ _)]) (show 0 < 2*k by omega)
    (fun _ _ h => disjoint_left.mpr (fun _ hv hu => h (unique k i hv hu))) ht univ
  rw [card_univ] at hm₁ hm₂
  rw [he,←hm₁,←hm₂]
  constructor
  · apply law_mono ht
    intro X _
    unfold testFn okay
    split
    case isTrue h => rw [if_pos (no_conflict d k (fun w => h w (mem_univ _)))]
    split <;> norm_num
  · apply law_mono ht
    intro X _
    unfold testFn okay
    split
    case isTrue h => rw [if_pos (show ∀ x ∈ univ, ¬street k i x ⊆ X from fun x _ => h _ (mem_image_of_mem (sheet k)
        (arc_in target (left x) i)))]
    split <;> norm_num

end
end Flagship.Containers.Routing.Reused.Hierarchy
