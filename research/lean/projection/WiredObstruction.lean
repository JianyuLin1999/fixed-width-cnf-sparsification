import HostRestriction

/-!
# The finite obstruction on the standard Boolean cube
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

open Typical
variable [Fintype I] [Nonempty I] [Fintype V] [Fintype W] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {r u c : ℕ} {P : Side (Finset V) A} {Q : Side (Finset W) B}
  {s : A → Finset V} {q : B → Finset W} {w ρ : ℝ}

/-- A common description-length obstruction for every admissible pair
of block systems. Every named coordinate occurs in a positive k-clause. -/
theorem finite (h : Regime ρ (size I) w (size A) (size B) c)
    (hk : 0 < k) (hr : r+u = k)
    (hp : P.Block w (blockRate w)) (hq : Q.Block w (blockRate w))
    (hw : Wires k r P s) (hz : Wires k u Q q)
    (hn : Fintype.card (Joint I V W) + k ≤ n)
    (D : Dictionary n) (hd : (2:ℝ)^n*D.card ≤ Real.exp (capacity ρ (size I) (size A) (size B))) :
    ∃ H : Graph n k, Occurs H ∧
      ∀ (M : ℕ) (δ : ℝ), (M:ℝ) ≤ Real.exp (ρ/64*(size I*w)) →
        0 ≤ δ → 2*Real.exp (-(ρ/64)*(size I*w)) < 1-δ →
        ¬represents D M δ (solutions (edges n k) H) := by
  let m := n-Fintype.card (Joint I V W)
  have hm : k ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    unfold m
    omega
  have hc : Fintype.card (Fin n) = Fintype.card (Joint I V W ⊕ Fin m) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    unfold m
    omega
  let f := Fintype.equivOfCardEq hc
  let e := divide I V W
  have hd' : ((fixed k f e D).card:ℝ) ≤ Real.exp (capacity ρ (size I) (size A) (size B)) := by
    refine le_trans ?_ hd
    exact_mod_cast fixed_card k f e D
  obtain ⟨G,_,hg⟩ := obstruct_few h hp hq (fixed k f e D) hd'
  have hs := actual_uniform hw hz hr G
  have ha := actual_appears hw hz G
  refine ⟨_,graph_occurs (fill_appears ha hk hm) f,?_⟩
  intro M δ hM hδ hcost
  exact host_hard f e (S:=pairs (P.product I) (Q.product I) G) hs hk
    ((change_dec _ _ _ _ _ _).not.mp (hg M δ hM hδ hcost))

end
end Robust.Cube
