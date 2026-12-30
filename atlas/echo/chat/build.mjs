import { build } from "esbuild";
import { mkdirSync, readFileSync, writeFileSync, existsSync } from "node:fs";
import { dirname } from "node:path";
import { fileURLToPath } from "node:url";

process.chdir(dirname(fileURLToPath(import.meta.url)));
const result=await build({entryPoints:["app.js"],bundle:true,write:false,
  platform:"browser",format:"iife",target:"es2022",minify:true,metafile:true,
  legalComments:"inline"});
const js=result.outputFiles[0].text.replace(/<\/script/gi, "<\\/script");
const css=readFileSync("../echo.css","utf8");
const html=readFileSync("frame.html","utf8")
  .replace("/* STYLES */",()=>css).replace("/* APP */",()=>js);
mkdirSync("dist",{recursive:true});
writeFileSync("dist/fold.html",html);
const notices=[];
const used=new Set(Object.keys(result.metafile.inputs)
  .filter(name=>name.startsWith("node_modules/"))
  .map(name=>name.match(/^node_modules\/(?:@[^/]+\/)?[^/]+/)[0]));
for (const pkg of [...used].sort()) {
  const meta=JSON.parse(readFileSync(pkg+"/package.json","utf8"));
  const notice=["LICENSE","LICENSE.md","LICENSE.txt","LICENSE-MIT","LICENSE-MIT.md"]
    .map(x=>pkg+"/"+x).find(existsSync);
  if (!notice) throw Error("No license text for "+pkg);
  notices.push(`${meta.name} ${meta.version} (${meta.license})\n\n${readFileSync(notice,"utf8")}`);
}
writeFileSync("dist/NOTICES.txt",notices.join("\n\n"));
console.log("Bundled local view", Buffer.byteLength(html),"bytes,",used.size,"third-party notices");
