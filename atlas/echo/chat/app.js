import { App } from "@modelcontextprotocol/ext-apps";
import "./locale.js";
import "../engine.js";
import "../fold.js";

const { t, $ } = UI;
const app = new App({name:"Two clocks", version:"1.0.0"});
let mirror;
let last;
let languageChanged = false;

function text(id,value) {
  $("#"+id).textContent = value;
}
function status(value) {
  text("status",value);
}
function translations() {
  for (const tag of document.querySelectorAll("[data-en]")) {
    tag.textContent = t(tag.dataset.en,tag.dataset.zh);
  }
  text("locale",t("中文","English"));
  document.title = t("Two clocks","两只钟");
}
function language(zh) {
  document.documentElement.lang=zh?"zh-Hans":"en";
  translations();
  if (!mirror) return;
  const {first,pair} = mirror.params();
  mirror.set(first,pair);
  status("");
}
function drawRoute(p,q) {
  const {a,b}=TwoClocks.route(p,q);
  status("A   "+a.join(" → ")+"\nB   "+b.join(" → "));
}
function recheck(d) {
  if (!d || ![7,14,-7,-14].includes(d.p)) throw Error("Bad row");
  const expected=TwoClocks.fold(Math.abs(d.p),Math.sign(d.p),d.index);
  if (!Object.keys(expected).every(key=>JSON.stringify(d[key])===JSON.stringify(expected[key])))
    throw Error("The two results disagree");
  return expected;
}
function display(reply) {
  try {
    const data=recheck(reply.structuredContent?.fold);
    if (!mirror) {
      $("#board").hidden=false;
      mirror=createClockMirror(()=>status(""),drawRoute);
    }
    mirror.set(data.p,data.index);
    last=data;
    status(t("Checked with the local tool and the reader.","本地工具与网页算法已分别复算，结果相同。"));
  } catch {
    status(t("Cannot verify this tool result.","这份工具结果未通过复算。"));
  }
}
$("#locale").onclick=()=>{
  languageChanged=true;
  language(document.documentElement.lang==="en");
};
$("#check").onclick=async()=>{
  const {first,pair}=mirror.params();
  $("#check").disabled=true;
  try {
    const result=await app.callServerTool({name:"reflect_echo",arguments:{p:first,index:pair}});
    const now=mirror.params();
    if (first===now.first && pair===now.pair) display(result);
  } catch {status(t("This host could not call the local checker.","当前客户端未能调用本地复核器。"));}
  finally {$("#check").disabled=false;}
};
$("#restore").onclick=()=>{
  if (!last) return;
  mirror.set(last.p,last.index);
  status("");
};
language(navigator.language.startsWith("zh"));
app.ontoolresult=display;
app.onhostcontextchanged=ctx=>{
  if (!languageChanged && ctx.locale) language(ctx.locale.startsWith("zh"));
};
app.connect().then(()=>{
  const ctx=app.getHostContext();
  if (!languageChanged && ctx?.locale) language(ctx.locale.startsWith("zh"));
}).catch(()=>status(t("Open this diagram in an MCP Apps host.","请在支持 MCP Apps 的客户端打开此图。")));
