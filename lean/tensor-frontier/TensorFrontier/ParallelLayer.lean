import TensorFrontier.GateLayers

/-! # Placing two circuits side by side, with disjoint internal gates -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {w : ℕ} {I J : Indices n} {p : I.I → R F n} {q : J.I → R F n}

set_option maxHeartbeats 800000 in
theorem Provides.parallel (a : Provides m w I p) (b : Provides m w J q) :
    Provides m w (I.plus J) (Sum.elim p q) := by
  obtain ⟨A⟩ := a
  obtain ⟨B⟩ := b
  let l (g : A.G) := (A.children g).map (Sum.inl : A.G → A.G ⊕ B.G)
  let r (g : B.G) := (B.children g).map (Sum.inr : B.G → A.G ⊕ B.G)
  refine ⟨{
    G := A.G ⊕ B.G
    level := Sum.elim A.level B.level
    op := Sum.elim A.op B.op
    inputs := Sum.elim A.inputs B.inputs
    children := Sum.elim l r
    val := Sum.elim A.val B.val
    lift := fun π => Equiv.sumCongr (A.lift π) (B.lift π)
    port := Sum.map A.port B.port
    bounded := limit_plus A.bounded B.bounded
    addr := A.addr.plus B.addr
    sparse := Sum.rec A.sparse B.sparse
    uses := ?_
    earlier := ?_
    computes := ?_
    op_eq := ?_
    inputs_eq := ?_
    children_eq := ?_
    fresh := ?_
    inj := ?_
    read := ?_
    send := ?_
    skew := ?_
    nodup := ?_
    single := ?_ }⟩
  · rintro (g|g) x hx <;> obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    · exact A.earlier g y hy
    · exact B.earlier g y hy
  · rintro (g|g)
    · simp only [Sum.elim_inl,l,Multiset.map_map]
      exact A.computes g
    · simp only [Sum.elim_inr,r,Multiset.map_map]
      exact B.computes g
  · rintro π (g|g)
    · exact A.op_eq π g
    · exact B.op_eq π g
  · rintro π (g|g)
    · exact A.inputs_eq π g
    · exact B.inputs_eq π g
  · rintro π (g|g)
    · simp only [Equiv.sumCongr_apply,Sum.map_inl,Sum.elim_inl,l,A.children_eq,
        Multiset.map_map]
      rfl
    · simp only [Equiv.sumCongr_apply,Sum.map_inr,Sum.elim_inr,r,B.children_eq,
        Multiset.map_map]
      rfl
  · rintro (i|j) (g|h) hy <;> obtain ⟨x,hx,e⟩ := Multiset.mem_map.mp hy
    · exact A.fresh i g ((Sum.inl.inj e) ▸ hx)
    · exact Sum.inr_ne_inl e
    · exact Sum.inl_ne_inr e
    · exact B.fresh j h ((Sum.inr.inj e) ▸ hx)
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (A.inj (Sum.inl.inj e))
    · exact (Sum.inl_ne_inr e).elim
    · exact (Sum.inr_ne_inl e).elim
    · exact congrArg Sum.inr (B.inj (Sum.inr.inj e))
  · rintro (i|j)
    · exact A.read i
    · exact B.read j
  · rintro π (i|j)
    · exact congrArg Sum.inl (A.send π i)
    · exact congrArg Sum.inr (B.send π j)
  · rintro ab (g|g) e
    · simpa only [Sum.elim_inl,l,Multiset.card_map] using A.skew ab g e
    · simpa only [Sum.elim_inr,r,Multiset.card_map] using B.skew ab g e
  · rintro f (g|g)
    · exact ⟨(A.nodup f g).1,(A.nodup f g).2.map Sum.inl_injective⟩
    · exact ⟨(B.nodup f g).1,(B.nodup f g).2.map Sum.inr_injective⟩
  · rintro f (g|g) (h|h) x u v <;>
      obtain ⟨y,a,rfl⟩ := Multiset.mem_map.mp u <;>
      obtain ⟨z,b,e⟩ := Multiset.mem_map.mp v
    · exact congrArg Sum.inl (A.single f _ _ _ a ((Sum.inl.inj e) ▸ b))
    · exact (Sum.inr_ne_inl e).elim
    · exact (Sum.inl_ne_inr e).elim
    · exact congrArg Sum.inr (B.single f _ _ _ a ((Sum.inr.inj e) ▸ b))

  · rintro (g|g)
    · rcases A.uses g with ⟨i,rfl⟩|⟨h,e⟩
      · exact Or.inl ⟨.inl i,rfl⟩
      · exact Or.inr ⟨.inl h,Multiset.mem_map.mpr ⟨_,e,rfl⟩⟩
    · rcases B.uses g with ⟨i,rfl⟩|⟨h,e⟩
      · exact Or.inl ⟨.inr i,rfl⟩
      · exact Or.inr ⟨.inr h,Multiset.mem_map.mpr ⟨_,e,rfl⟩⟩

end TensorFrontier.Hom.Sym
