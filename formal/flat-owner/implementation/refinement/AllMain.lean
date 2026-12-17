import FlatV.AllResult

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- One entry point for every successful execution of the pinned bytes. Calldata
fits a word, as in every EVM frame (the proof slices of the mutations are read
through offsets that must not wrap). -/
theorem refines (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (sound : Sound s b d c m e reads)
    (run : Exec 0 s b (.ok d)) : Result s b d c m e reads := by
  have approve (sel : Sign.Selector s) : Result s b d c m e reads := by
    obtain ⟨hash,chain,genesis,src,env,verify⟩ := sound.approval sel
    have height := sound.bounded.voter image fresh fork sel run hash chain genesis src
    obtain ⟨envelope,same,magic,result⟩ := Sign.signed_bridge image fresh fork sel run
      (c := c) (m := m) (e := e.votes) ⟨hash,chain,genesis,src,height,env,verify⟩
    exact .inr (.inl ⟨sel,same,magic,envelope,result⟩)
  rcases cases_of_run image fresh fork run with sel | sel | sel | sel | sel | sel | view
  · obtain ⟨_,_,i,j,u,st,kept,bridge⟩ := Config.configure_bridge image fresh fork sel run data
    have ctx := sound.configure sel i j u st kept
    obtain ⟨_,g,_,_,_,step,post,manager⟩ := bridge c m e reads ctx
    exact .inl ⟨ctx.pre,_,_,_,_,.configure sel g,step,post,manager,sound.bounded.configure s g⟩
  · obtain ⟨o,alike,bridge⟩ := Edit.edit_bridge image fresh fork sel run data
    have ctx := sound.edit sel o alike
    obtain ⟨_,g,found,_,bytes,step,post,manager⟩ := bridge c m e reads ctx
    exact .inl ⟨ctx.pre,_,_,_,_,.edit sel found bytes,step,post,manager,
      sound.bounded.edit image fresh fork sel ctx.sep run g⟩
  · obtain ⟨_,u,obs,bridge⟩ := Reset.reset_bridge image fresh fork sel run data
    have ctx := (sound.reset sel u obs).context
    obtain ⟨_,_,_,_,step,post,manager⟩ := bridge c m e reads ctx
    exact .inl ⟨ctx.pre,_,_,_,_,.reset sel,step,post,manager,Bounded.reset s m⟩
  · have ctx := sound.retire sel
    obtain ⟨g,_,step,post,manager⟩ := retire_step image fresh fork sel run data ctx
    exact .inl ⟨ctx.pre,_,_,_,_,.retire sel g,step,post,manager,sound.bounded.retire step⟩
  · exact approve (.inl sel)
  · exact approve (.inr sel)
  exact .inr (.inr view)

theorem Result.transport {post : Devm} (result : Result s b d c m e reads)
    (state : post.getStor = d.getStor) (out : post.output = d.output) :
    Result s b post c m e reads := by
  rcases result with ⟨pre,a,r,c',t,decoded,step,rep,mgr,bound⟩ | ⟨sel,same,word,rest⟩ | ⟨view,same⟩
  · have eq : words s post = words s d := funext (sto_of_stor (congrFun state) s.currentTarget)
    exact .inl ⟨pre,a,r,c',t,decoded,step,by rw [eq]; exact rep,mgr,bound⟩
  · exact .inr (.inl ⟨sel,state.trans same,out.trans word,rest⟩)
  exact .inr (.inr ⟨view,state.trans same⟩)

end Blanc.Lift.FlatSafeOwner.All
