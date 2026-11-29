#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
root=$PWD
source tlc-runtime/toolchain.env
revision=${1:?Pass an upstream TLC commit SHA}
workspace=${2:?Pass a build directory}
if [[ $(uname -sm) != "Linux x86_64" ]]; then
    echo "The pinned Web Image compiler build requires Linux x86_64." >&2
    exit 1
fi

cache=${TLC_TOOL_CACHE:-"$root/.tlc/tools"}
mkdir -p "$cache"
cache=$(cd "$cache" && pwd)

download() {
    local url=$1 checksum=$2 output=$3
    if [[ ! -f $output ]]; then
        curl --fail --silent --show-error --location --retry 2 --output "$output" "$url"
    fi
    printf '%s  %s\n' "$checksum" "$output" | sha256sum --check
}

graal="$cache/graalvm-$GRAALVM_VERSION"
binaryen="$cache/binaryen-$BINARYEN_VERSION"
if [[ ! -x $graal/bin/native-image ]]; then
    download "$GRAALVM_URL" "$GRAALVM_SHA256" "$workspace/graalvm.tgz"
    mkdir -p "$workspace/graalvm"
    tar -xzf "$workspace/graalvm.tgz" -C "$workspace/graalvm" --strip-components=1
    mv -T "$workspace/graalvm" "$graal"
fi
if [[ ! -x $binaryen/bin/wasm-as ]]; then
    download "https://github.com/WebAssembly/binaryen/releases/download/version_$BINARYEN_VERSION/binaryen-version_$BINARYEN_VERSION-x86_64-linux.tar.gz" \
        "$BINARYEN_SHA256" "$workspace/binaryen.tgz"
    mkdir -p "$workspace/binaryen"
    tar -xzf "$workspace/binaryen.tgz" -C "$workspace/binaryen" --strip-components=1
    mv -T "$workspace/binaryen" "$binaryen"
fi

ant="$cache/ant-$ANT_VERSION.jar"
launcher="$cache/ant-launcher-$ANT_VERSION.jar"
download "https://repo.maven.apache.org/maven2/org/apache/ant/ant/$ANT_VERSION/ant-$ANT_VERSION.jar" "$ANT_SHA256" "$ant"
download "https://repo.maven.apache.org/maven2/org/apache/ant/ant-launcher/$ANT_VERSION/ant-launcher-$ANT_VERSION.jar" "$ANT_LAUNCHER_SHA256" "$launcher"
export PATH="$graal/bin:$binaryen/bin:$PATH"
export JAVA_HOME="$graal"

checkout="$workspace/upstream"
git init -q "$checkout"
git -C "$checkout" fetch --quiet --depth 1 https://github.com/tlaplus/tlaplus.git "$revision"
git -C "$checkout" switch --quiet --detach FETCH_HEAD
test "$(git -C "$checkout" rev-parse HEAD)" = "$revision"
echo "Building TLC upstream $revision"
tools="$checkout/tlatools/org.lamport.tlatools"
(
    cd "$tools"
    # The upstream JGit task cannot walk a shallow checkout. Provide the exact revision instead.
    java -cp "$ant:$launcher" org.apache.tools.ant.launch.Launcher -f customBuild.xml \
        "-Dgit.revision=$revision" "-Dgit.shortRevision=${revision:0:7}" compile compile-test dist
)
jar="$tools/dist/tla2tools.jar"
test -s "$jar"

patch="$root/tlc-runtime/browser.patch"
git -C "$checkout" apply --whitespace=nowarn "$patch"
mapfile -t patched_sources < <(git -C "$checkout" diff --name-only -- '*.java')
for index in "${!patched_sources[@]}"; do
    patched_sources[index]="$checkout/${patched_sources[index]}"
done
mapfile -d '' -t bridge_sources < <(git ls-files -z -- 'tlc-runtime/*.java')
javac --add-modules org.graalvm.webimage.api -cp "$jar" -d "$workspace/classes" \
    "${patched_sources[@]}" "${bridge_sources[@]}"
cd "$workspace"

jar tf "$jar" | node -e '
    const { readFileSync } = require("node:fs");
    const reflection = readFileSync(0, "utf8").split("\n")
        .filter(name => /^tlc2\/module\/\w+\.class$/.test(name))
        .map(name => ({
            name: name.slice(0, -6).replaceAll("/", "."),
            allDeclaredMethods: true,
            allPublicFields: true,
            allPublicConstructors: true,
        }));
    reflection.push({name: "tlc2.tool.fp.MemFPSet", allPublicConstructors: true});
    console.log(JSON.stringify(reflection));
' > reflect-config.json
native-image --tool:svm-wasm --parallelism=4 -J-Xmx4g \
    -H:+UnlockExperimentalVMOptions -H:-AutoRunVM \
    '-H:IncludeResources=.*(\.(tla|cfg)|META-INF/MANIFEST\.MF)' \
    -H:ReflectionConfigurationFiles=reflect-config.json -cp "classes:$jar" BrowserTlc tlc

mkdir -p bundle/assets/licenses
cp tlc.js tlc.js.wasm "$root/tlc-runtime/worker.js" bundle/assets/
cp "$jar" bundle/tla2tools.jar
licenses="$workspace/bundle/assets/licenses"
cp "$checkout/LICENSE" "$licenses/TLA-LICENSE.txt"
cp "$tools/doc/License.txt" "$tools/lib/gson/gson-LICENSE" "$tools/lib/jline/jline-LICENSE.txt" \
    "$tools/lib/vendored-jars.json" "$licenses/"
cp "$graal/LICENSE.txt" "$graal/NOTICE.txt" "$licenses/"
cp -rL "$graal/legal" "$licenses/graalvm"
for library in "$tools/lib/javax.mail/"*.jar "$tools/lib/lsp/"*.jar; do
    notices="$licenses/${library##*/}"
    mkdir -p "$notices"
    (
        cd "$notices"
        jar xf "$library" META-INF/LICENSE.txt META-INF/LICENSE.md META-INF/NOTICE.txt META-INF/NOTICE.md about.html about_files
    )
done
