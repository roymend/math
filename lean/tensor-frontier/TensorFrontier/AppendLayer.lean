import TensorFrontier.GateLayers

/-! # Appending a layer to a circuit -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {w : ℕ} {I J : Indices n} {p : I.I → R F n} {q : J.I → R F n}

set_option maxHeartbeats 800000 in
theorem Provides.step (h : Provides m w I p) (cap : J.Bounded w) (B : Layer m I J p q) :
    Provides m w J q := by
  obtain ⟨A⟩ := h
  let wire : I.I → A.G ⊕ J.I := Sum.inl ∘ A.port
  have iw : Function.Injective wire := Sum.inl_injective.comp A.inj
  let old (g : A.G) := (A.children g).map (Sum.inl : A.G → A.G ⊕ J.I)
  let new (j : J.I) := (B.wires j).map wire
  have disturb (g : A.G) (j : J.I) {x} (u : x ∈ old g) (v : x ∈ new j) : False := by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp u
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp v
    have e : A.port i = z := Sum.inl.inj hi
    exact A.fresh i g (e.symm ▸ hz)
  refine ⟨{
    G := A.G ⊕ J.I
    level := Sum.elim A.level (fun _ => univ.sup A.level + 1)
    op := Sum.elim A.op (fun _ => B.product)
    inputs := Sum.elim A.inputs B.inputs
    children := Sum.elim old new
    val := Sum.elim A.val q
    lift := fun π => Equiv.sumCongr (A.lift π) (J.move π)
    port := Sum.inr
    inj := Sum.inr_injective
    bounded := limit_plus A.bounded cap
    addr := A.addr.plus J.addr
    sparse := Sum.rec A.sparse B.sparse
    uses := ?_
    read := fun _ => rfl
    send := fun _ _ => rfl
    earlier := ?_
    computes := ?_
    op_eq := ?_
    inputs_eq := ?_
    children_eq := ?_
    fresh := ?_
    skew := ?_
    nodup := ?_
    single := ?_ }⟩
  · rintro (g|j) x hx
    · obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact A.earlier g z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.lt_succ_of_le (le_sup (f := A.level) (mem_univ (A.port i)))
  · rintro (g|j)
    · simp only [Sum.elim_inl,old,Multiset.map_map]
      exact A.computes g
    · have eq : Sum.elim A.val q ∘ wire = p := funext A.read
      simp only [Sum.elim_inr,new,Multiset.map_map,eq]
      exact B.computes j
  · rintro π (g|j)
    · exact A.op_eq π g
    · rfl
  · rintro π (g|j)
    · exact A.inputs_eq π g
    · exact B.inputs_eq π j
  · rintro π (g|j)
    · simp only [Equiv.sumCongr_apply,Sum.map_inl,Sum.elim_inl,old,A.children_eq,
        Multiset.map_map]
      rfl
    · simp only [Equiv.sumCongr_apply,Sum.map_inr,Sum.elim_inr,new,B.wires_eq,
        Multiset.map_map]
      apply Multiset.map_congr rfl
      intro i _
      exact congrArg Sum.inl (A.send π i).symm
  · rintro i (g|j) hm
    · obtain ⟨x,_,he⟩ := Multiset.mem_map.mp hm
      contradiction
    · obtain ⟨x,_,he⟩ := Multiset.mem_map.mp hm
      exact Sum.inl_ne_inr he
  · rintro ab (g|j) e
    · simpa only [Sum.elim_inl,old,Multiset.card_map] using A.skew ab g e
    · simpa only [Sum.elim_inr,new,Multiset.card_map] using B.skew ab e j
  · rintro f (g|j)
    · exact ⟨(A.nodup f g).1,(A.nodup f g).2.map Sum.inl_injective⟩
    · exact ⟨(B.nodup f j).1,(B.nodup f j).2.map iw⟩
  · rintro f (g|i) (h|j) x u v
    · obtain ⟨y,a,rfl⟩ := Multiset.mem_map.mp u
      obtain ⟨z,b,e⟩ := Multiset.mem_map.mp v
      have eq := Sum.inl.inj e
      subst z
      exact congrArg Sum.inl (A.single f _ _ _ a b)
    · exact (disturb g j u v).elim
    · exact (disturb h i v u).elim
    · obtain ⟨y,a,rfl⟩ := Multiset.mem_map.mp u
      obtain ⟨z,b,e⟩ := Multiset.mem_map.mp v
      have eq := iw e
      subst z
      exact congrArg Sum.inr (B.single f _ _ _ a b)

  · rintro (g|j)
    · rcases A.uses g with ⟨i,rfl⟩|⟨h,e⟩
      · obtain ⟨j,hj⟩ := B.cover i
        exact Or.inr ⟨.inr j,Multiset.mem_map.mpr ⟨i,hj,rfl⟩⟩
      · exact Or.inr ⟨.inl h,Multiset.mem_map.mpr ⟨_,e,rfl⟩⟩
    · exact Or.inl ⟨j,rfl⟩

end TensorFrontier.Hom.Sym
