import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.PrintStream;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Locale;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.graalvm.webimage.api.JS;

import tlc2.TLC;
import tlc2.output.EC;
import util.FilenameToStream;
import util.ToolIO;

public final class BrowserTlc {
    private static final Pattern HEADER = Pattern.compile("^\\s*-{4,}\\s+MODULE\\s+(\\w+)\\s+-{4,}", Pattern.MULTILINE);
    private static final Pattern MODULE_FILE = Pattern.compile("\\w+\\.tla");

    @JS("postMessage({ type: 'started' });")
    static native void started();

    @JS.Coerce
    @JS(args = "text", value = "postMessage({ type: 'output', text });")
    static native void output(String text);

    private static final class WorkerOutput extends OutputStream {
        private final ByteArrayOutputStream line = new ByteArrayOutputStream();

        @Override
        public void write(int value) {
            line.write(value);
            if (value == '\n') flush();
        }

        @Override
        public void flush() {
            if (line.size() == 0) return;
            output(line.toString(StandardCharsets.UTF_8));
            line.reset();
        }
    }

    public static void main(String[] args) throws IOException {
        started();
        System.setProperty("tlc2.tool.queue.IStateQueue", "MemStateQueue");
        System.setProperty("tlc2.tool.fp.FPSet.impl", "tlc2.tool.fp.MemFPSet");
        final PrintStream log = new PrintStream(new WorkerOutput(), false, StandardCharsets.UTF_8);
        ToolIO.out = log;
        ToolIO.err = log;

        final int code = run(args, log);
        log.flush();
        System.exit(code);
    }

    private static int run(String[] args, PrintStream log) throws IOException {
        final String source = args[0];
        final Matcher header = HEADER.matcher(source);
        if (!header.find()) {
            log.println("Error: The specification needs a valid TLA+ module header.");
            return 1;
        }
        final Path directory = Files.createDirectories(Path.of("/workspace"));
        final String module = header.group(1);
        final Path model = Files.writeString(directory.resolve(module + ".tla"), source);
        final Path cfg = Files.writeString(directory.resolve(module + ".cfg"), args[1]);
        for (int i = 2; i < args.length; i += 2) {
            final String name = args[i];
            if (!MODULE_FILE.matcher(name).matches() || Files.exists(directory.resolve(name))) {
                log.println("Error: Invalid or conflicting module filename: " + name);
                return 1;
            }
            Files.writeString(directory.resolve(name), args[i + 1]);
        }

        final TLC tlc = new TLC();
        if (!tlc.handleParameters(new String[]{
                "-workers", "1", "-config", cfg.toString(),
                "-metadir", directory.resolve("states").toString(),
                "-checkpoint", "0", "-noGenerateSpecTE", model.toString()
        })) {
            return 1;
        }
        tlc.setResolver(new BrowserResolver(directory));
        return EC.ExitStatus.errorConstantToExitStatus(tlc.process());
    }

    private static final class BrowserResolver implements FilenameToStream {
        private final Path directory;
        private final Path library;

        BrowserResolver(Path directory) throws IOException {
            this.directory = directory;
            this.library = Files.createDirectory(directory.resolve("standard"));
        }

        @Override
        public TLAFile resolve(String filename, boolean module) {
            if (module) {
                if (filename.toLowerCase(Locale.ROOT).endsWith(".tla")) {
                    filename = filename.substring(0, filename.length() - 4);
                }
                filename += ".tla";
            }
            final Path local = directory.resolve(filename).normalize();
            if (!local.startsWith(directory)) {
                throw new IllegalArgumentException("Invalid module path: " + filename);
            }
            if (Files.isRegularFile(local) || !module) {
                return new TLAFile(local.toString(), false, this);
            }
            // Web Image paths have a Jimfs URI; its URLs cannot be opened by TLC's default resolver.
            final String name = local.getFileName().toString();
            final Path bundled = library.resolve(name);
            if (Files.isRegularFile(bundled)) {
                return new TLAFile(bundled.toString(), true, this);
            }
            try (InputStream input = BrowserTlc.class.getResourceAsStream(
                    "/tla2sany/StandardModules/" + name)) {
                if (input != null) {
                    Files.copy(input, bundled);
                    return new TLAFile(bundled.toString(), true, this);
                }
            } catch (IOException error) {
                throw new UncheckedIOException("Cannot resolve module " + filename, error);
            }
            return new TLAFile(local.toString(), false, this);
        }

        @Override
        public String getFullPath() {
            return directory + ", bundled standard modules";
        }

        @Override
        public boolean isStandardModule(String moduleName) {
            return resolve(moduleName, true).isLibraryModule();
        }
    }
}
