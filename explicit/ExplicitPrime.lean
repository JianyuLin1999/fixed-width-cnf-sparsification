import ExplicitBlock
import Mathlib.Data.ZMod.Basic
namespace ExplicitCNF
open Finset Phase3.StandardModel Phase9.LocalBarrier ExactWidth.Prefix
open scoped Classical
variable {p s r : ℕ} [Fact p.Prime]

def initialCols (hp : s ≤ p) : Fin s ↪ ZMod p :=
  (Fin.castLEEmb hp).trans (ZMod.finEquiv p).toEquiv.toEmbedding

def halfField (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.map (initialCols (s:=p/2) (Nat.div_le_self p 2))
@[simp] theorem card_halfField : (halfField p).card = p/2 := by simp [halfField]
noncomputable abbrev coeffs (p r : ℕ) [Fact p.Prime] := seeds r (halfField p)
theorem coeffs_half : 2*(coeffs p r).card ≤ Fintype.card (ZMod p)^(r+1) := by
  apply half_seeds
  rw [card_halfField, ZMod.card]; omega
theorem coeffs_third : Fintype.card (ZMod p)^(r+1) ≤ 3*(coeffs p r).card := by
  apply third_seeds
  rw [card_halfField, ZMod.card]; have := (Fact.out : p.Prime).two_le; omega

theorem coeffs_non : (coeffs p r).Nonempty := by
  apply card_pos.mp
  rw [coeffs, card_seeds, card_halfField, ZMod.card]
  have := (Fact.out : p.Prime).two_le
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

theorem holes_occur {F X : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    {k : ℕ} (x : X ↪ F) (W : Finset (Fin k → F)) (hk : 2≤k) (hc : k≤Fintype.card (X×F)) :
    ∀ v, ∃ e ∈ holes x W, v∈e := by
  classical
  intro v
  obtain ⟨b,hb⟩ := exists_ne v.2
  let z : X × F := (v.1,b)
  have fresh : z ≠ v := fun h => hb (congrArg Prod.snd h)
  obtain ⟨e,sub,_,ec⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({z,v} : Finset (X×F))) (by simpa [fresh] using hk) (by simpa using hc)
  have zv : z∈e := sub (by simp)
  have vv : v∈e := sub (by simp)
  refine ⟨e,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,?_⟩,vv⟩
  intro usedE
  obtain ⟨f,_,he⟩ := mem_biUnion.mp usedE
  exact fresh (cols_inj x (mem_powersetCard.mp he).1 zv vv rfl)

end ExplicitCNF
